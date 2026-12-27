'use strict';
// Run scripts/host in a real VS Code, the one VSCODE_EXECUTABLE names or the
// installed one, against the server GRADED_LSP names or the workspace's
// build. Arguments given to this script are passed on to VS Code, as
// --no-sandbox is where Electron's sandbox is unavailable.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const root = path.resolve(__dirname, '..');
const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-vscode-host-'));
const workspace = path.join(temporary, 'workspace');
fs.mkdirSync(path.join(workspace, '.vscode'), {recursive:true});
fs.writeFileSync(path.join(workspace, '.vscode', 'settings.json'), JSON.stringify({
  'graded.serverPath': process.env.GRADED_LSP || path.resolve(root, '../../_build/default/bin/graded_lsp.exe'),
  'graded.theoryRoot': '.', 'graded.revealGoals': true,
  'workbench.startupEditor': 'none', 'window.restoreWindows': 'none', 'update.mode': 'none'
}));
fs.writeFileSync(path.join(workspace, 'Example.grd'), `theory Example where
section Values
data maybe α
 = Nothing
 | Just α
def identity : α -> α
where identity x = x
lemma same:
 shows identity (Just x) = Just x
 by (simp add: identity.def)

section Structured
lemma staged: shows Zero = Zero
proof
  let ?zero = Zero
  presume pending: ?zero = ?zero
  show ?thesis by exact pending
  show ?thesis by refl
qed
lemma witness_rule: obtains n : nat where n = Zero
proof
  show ?thesis by (rule that[of Zero]; refl)
qed
lemmas natural_induction = nat.induct[case_names base step]
fun copy : nat → nat where
  copy Zero = Zero |
  copy (Suc n) = Suc (copy n)
lemma copy_identity: shows copy n = n
proof (induct n using natural_induction)
  case (step k)
  show ?case by (simp (no_asm) only: copy.simps step.IH; refl)
next
  case base
  show ?case by (simp (no_asm) only: copy.simps; refl)
qed
lemma local_bundle: shows Zero = Zero
proof
  bundle Words where
    notation origin_word : "origin_mark" at 1001 = Zero
  end
  include Words
  show origin_mark = Zero by refl
qed
locale Premise = fixes p : prop assumes holds: p
locale Pair = Left: Premise p + Right: Premise q + fixes p q : prop where
  lemma combined: shows p ∧ q
  proof
    show p ∧ q by (split; (exact Left.holds | exact Right.holds))
  qed
end
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  declare successor.def [simp]
  lemma equation: shows successor = Suc n
  proof
    show successor = Suc n by exact successor.def
  qed
end
context Offset where
  lemma automatic: shows successor = Suc n
  proof
    show successor = Suc n by (simp (no_asm); refl)
  qed
end
locale BundleOffset = fixes n : nat where
  def following : nat where following = Suc n
  bundle Equations where
    declare following.def [simp]
    notation origin_word : "bundle_origin" at 1001 = n
    notation following_word : "bundle_following" at 1001 = following
  end
end
interpretation Bundled: BundleOffset Zero by truth
lemma bundled: shows Bundled.following = Suc Zero
proof
  include Bundled.Equations
  show bundle_following = Suc bundle_origin by (simp (no_asm); refl)
qed
lemma selected_pipeline:
  fixes p q r : prop assumes first: p and second: q and step: p ⇒ q ⇒ r shows r
proof
  note rules = first step
  note premises = second first
  show r by exact rules(2)[OF premises(2)][OF premises(1)]
qed
notepad proof
  have local_truth: T by truth
  note retained = local_truth
qed
/// The identity, $f(x) = x$; compare [\`same\`].
def documented_identity : α -> α
where documented_identity x = x
lemma documented_use: shows documented_identity Zero = Zero by (simp add: documented_identity.def)

/// A continuation carrier.
alias continuation α = (α → prop) → prop
lemma alias_reflexive:
  fixes k : continuation nat
  shows k = k
by refl

`);
const resultPath = path.join(temporary, 'result.json');
const executable = process.env.VSCODE_EXECUTABLE || (process.platform === 'darwin'
  ? '/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code' : 'code');
console.log(`Extension-host artifacts: ${temporary}`);
const result = spawnSync(executable, ['--new-window', '--wait', '--skip-welcome', '--skip-release-notes',
  '--disable-workspace-trust', '--disable-extensions', '--user-data-dir', path.join(temporary, 'profile'),
  '--extensions-dir', path.join(temporary, 'extensions'), `--extensionDevelopmentPath=${root}`,
  `--extensionTestsPath=${path.join(__dirname, 'host')}`, ...process.argv.slice(2), workspace],
{env:{...process.env, GRADED_TEST_RESULT:resultPath}, encoding:'utf8', timeout:1800000}); // Only a hung host takes half an hour.
if (result.stdout) console.log(result.stdout);
if (result.stderr) console.error(result.stderr);
if (fs.existsSync(resultPath)) {
  const report = JSON.parse(fs.readFileSync(resultPath, 'utf8')); console.log(JSON.stringify(report, null, 2));
  process.exitCode = report.error || result.status !== 0 ? 1 : 0;
} else { console.error(result.error || 'The extension host did not produce a report.'); process.exitCode = 1; }
