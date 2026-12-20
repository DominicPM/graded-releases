//! Exact integer and rational values for explicitly contracted Graded exports.
//!
//! Rational values are reduced and have positive denominators. Arithmetic uses
//! unbounded integers, subject to available memory; it never silently wraps or
//! rounds. These implementations and the Rust toolchain are external to the
//! Graded kernel and do not constitute a machine-checked native-code proof.

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer as _;
use num_traits::{Signed, Zero};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};
use std::str::FromStr;

/// The target representation of a source integer.
///
/// A value that fits in an `i64` is held inline, so that cloning, comparing
/// and small arithmetic allocate nothing; a larger value is held as a
/// `BigInt`. Every operation computes on inline values by checked native
/// arithmetic, promotes on overflow and demotes a result that fits again, so
/// the representation of each number is unique and the derived equality and
/// hash are those of the number.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Integer(Value);

/// The two representations of an integer; `Big` holds only values outside
/// the range of `i64`.
#[derive(Clone, Eq, Hash, PartialEq)]
enum Value {
    Small(i64),
    Big(BigInt),
}
/// The target representation of a source natural number.
///
/// A value that fits in a `u64` is held inline, so that cloning, comparing
/// and small arithmetic allocate nothing; a larger value is held as a
/// `BigUint`. Every operation promotes on overflow and demotes a result that
/// fits again, so the representation of each number is unique and the derived
/// equality and hash are those of the number.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Natural(Magnitude);

/// The two representations of a natural; `Big` holds only values above
/// `u64::MAX`.
#[derive(Clone, Eq, Hash, PartialEq)]
enum Magnitude {
    Small(u64),
    Big(BigUint),
}

impl Natural {
    /// The canonical representation of an arbitrary-precision value.
    fn from_big(value: BigUint) -> Self {
        match u64::try_from(&value) {
            Ok(small) => Natural(Magnitude::Small(small)),
            Err(_) => Natural(Magnitude::Big(value)),
        }
    }

    /// The value as an arbitrary-precision natural.
    pub fn to_biguint(&self) -> BigUint {
        match &self.0 {
            Magnitude::Small(value) => BigUint::from(*value),
            Magnitude::Big(value) => value.clone(),
        }
    }

    /// The value as an arbitrary-precision natural, consuming it.
    pub fn into_biguint(self) -> BigUint {
        match self.0 {
            Magnitude::Small(value) => BigUint::from(value),
            Magnitude::Big(value) => value,
        }
    }

    /// The value as a `u64`, if it fits.
    pub fn to_u64(&self) -> Option<u64> {
        match self.0 {
            Magnitude::Small(value) => Some(value),
            Magnitude::Big(_) => None,
        }
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.0 == Magnitude::Small(0)
    }
}

impl From<u64> for Natural {
    fn from(value: u64) -> Self {
        Natural(Magnitude::Small(value))
    }
}

impl From<BigUint> for Natural {
    fn from(value: BigUint) -> Self {
        Natural::from_big(value)
    }
}

impl From<Natural> for BigUint {
    fn from(value: Natural) -> Self {
        value.into_biguint()
    }
}

impl From<Natural> for Integer {
    fn from(value: Natural) -> Self {
        match value.0 {
            Magnitude::Small(small) => Integer::from(small),
            Magnitude::Big(big) => Integer::from_big(BigInt::from(big)),
        }
    }
}

impl Integer {
    /// The canonical representation of an arbitrary-precision value.
    fn from_big(value: BigInt) -> Self {
        match i64::try_from(&value) {
            Ok(small) => Integer(Value::Small(small)),
            Err(_) => Integer(Value::Big(value)),
        }
    }

    /// The value as an arbitrary-precision integer.
    pub fn to_bigint(&self) -> BigInt {
        match &self.0 {
            Value::Small(value) => BigInt::from(*value),
            Value::Big(value) => value.clone(),
        }
    }

    /// The value as an arbitrary-precision integer, consuming it.
    pub fn into_bigint(self) -> BigInt {
        match self.0 {
            Value::Small(value) => BigInt::from(value),
            Value::Big(value) => value,
        }
    }

    /// The value as an `i64`, if it fits.
    pub fn to_i64(&self) -> Option<i64> {
        match self.0 {
            Value::Small(value) => Some(value),
            Value::Big(_) => None,
        }
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.0 == Value::Small(0)
    }

    /// Whether the value is below zero.
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Value::Small(value) => *value < 0,
            Value::Big(value) => value.is_negative(),
        }
    }
}

impl From<i64> for Integer {
    fn from(value: i64) -> Self {
        Integer(Value::Small(value))
    }
}

impl From<i32> for Integer {
    fn from(value: i32) -> Self {
        Integer(Value::Small(i64::from(value)))
    }
}

impl From<u64> for Integer {
    fn from(value: u64) -> Self {
        match i64::try_from(value) {
            Ok(small) => Integer(Value::Small(small)),
            Err(_) => Integer(Value::Big(BigInt::from(value))),
        }
    }
}

impl From<BigInt> for Integer {
    fn from(value: BigInt) -> Self {
        Integer::from_big(value)
    }
}

impl From<BigUint> for Integer {
    fn from(value: BigUint) -> Self {
        Integer::from_big(BigInt::from(value))
    }
}

impl From<Integer> for BigInt {
    fn from(value: Integer) -> Self {
        value.into_bigint()
    }
}

impl FromStr for Integer {
    type Err = num_bigint::ParseBigIntError;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text.parse::<i64>() {
            Ok(value) => Ok(Integer::from(value)),
            Err(_) => text.parse::<BigInt>().map(Integer::from_big),
        }
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Value::Small(left), Value::Small(right)) => left.cmp(right),
            (Value::Small(_), Value::Big(right)) => {
                if right.is_negative() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Value::Big(left), Value::Small(_)) => {
                if left.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (Value::Big(left), Value::Big(right)) => left.cmp(right),
        }
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Value::Small(value) => fmt::Display::fmt(value, formatter),
            Value::Big(value) => fmt::Display::fmt(value, formatter),
        }
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl Add for Integer {
    type Output = Integer;
    fn add(self, right: Integer) -> Integer {
        add_integer(self, right)
    }
}

impl Sub for Integer {
    type Output = Integer;
    fn sub(self, right: Integer) -> Integer {
        add_integer(self, negate_integer(right))
    }
}

impl Mul for Integer {
    type Output = Integer;
    fn mul(self, right: Integer) -> Integer {
        multiply_integer(self, right)
    }
}

impl Neg for Integer {
    type Output = Integer;
    fn neg(self) -> Integer {
        negate_integer(self)
    }
}

impl Ord for Natural {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Magnitude::Small(left), Magnitude::Small(right)) => left.cmp(right),
            (Magnitude::Small(_), Magnitude::Big(_)) => Ordering::Less,
            (Magnitude::Big(_), Magnitude::Small(_)) => Ordering::Greater,
            (Magnitude::Big(left), Magnitude::Big(right)) => left.cmp(right),
        }
    }
}

impl PartialOrd for Natural {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Natural {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Magnitude::Small(value) => fmt::Display::fmt(value, formatter),
            Magnitude::Big(value) => fmt::Display::fmt(value, formatter),
        }
    }
}

impl fmt::Debug for Natural {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

/// A reduced fraction with a strictly positive denominator.
///
/// Its parts are the runtime's own integers and naturals, so a numerator
/// that fits an `i64` and a denominator that fits a `u64` are held inline.
/// Arithmetic on two such rationals computes its cross products and sums in
/// 128-bit arithmetic, where they cannot overflow except for a sum that is
/// tested, reduces by a 128-bit greatest common divisor, and promotes only a
/// part that does not fit again.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Rational {
    numerator: Integer,
    denominator: Natural,
}

/// The greatest common divisor of two 128-bit naturals.
fn gcd_wide(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

impl Rational {
    /// Normalize a fraction, returning `None` exactly when its denominator is zero.
    pub fn new(numerator: Integer, denominator: Natural) -> Option<Self> {
        if denominator.is_zero() {
            return None;
        }
        match (numerator.to_i64(), denominator.to_u64()) {
            (Some(numerator), Some(denominator)) => {
                Some(Self::wide(i128::from(numerator), u128::from(denominator)))
            }
            _ => Self::reduce(numerator.into_bigint(), denominator.into_biguint()),
        }
    }

    /// Normalize a fraction with an arbitrary-precision denominator.
    fn reduce(numerator: BigInt, denominator: BigUint) -> Option<Self> {
        if denominator.is_zero() {
            return None;
        }
        let gcd = numerator.magnitude().gcd(&denominator);
        let numerator = numerator / BigInt::from(gcd.clone());
        let denominator = denominator / gcd;
        Some(Self {
            numerator: Integer::from_big(numerator),
            denominator: Natural::from_big(denominator),
        })
    }

    /// Normalize a fraction whose positive denominator and numerator below
    /// 2^127 in magnitude were computed in 128-bit arithmetic.
    fn wide(numerator: i128, denominator: u128) -> Self {
        if numerator == 0 {
            return Self::from_integer(zero_integer());
        }
        let common = gcd_wide(numerator.unsigned_abs(), denominator);
        // The divisor divides the numerator, so it is below 2^127.
        let numerator = numerator / common as i128;
        let denominator = denominator / common;
        let numerator = match i64::try_from(numerator) {
            Ok(small) => Integer::from(small),
            Err(_) => Integer::from_big(BigInt::from(numerator)),
        };
        let denominator = match u64::try_from(denominator) {
            Ok(small) => Natural::from(small),
            Err(_) => Natural::from_big(BigUint::from(denominator)),
        };
        Self {
            numerator,
            denominator,
        }
    }

    /// The numerator and denominator, widened, when both are held inline.
    fn small_parts(&self) -> Option<(i128, u128)> {
        match (self.numerator.to_i64(), self.denominator.to_u64()) {
            (Some(numerator), Some(denominator)) => {
                Some((i128::from(numerator), u128::from(denominator)))
            }
            _ => None,
        }
    }

    /// The numerator and denominator as arbitrary-precision values.
    fn big_parts(self) -> (BigInt, BigUint) {
        (
            self.numerator.into_bigint(),
            self.denominator.into_biguint(),
        )
    }

    /// The Graded representative `(numerator, denominator_code)` denotes
    /// `numerator / (denominator_code + 1)` and therefore always succeeds.
    pub fn from_representative(numerator: Integer, denominator_code: Natural) -> Self {
        Self::new(numerator, successor_natural(denominator_code))
            .expect("a natural plus one is positive")
    }

    /// Embed an integer as a fraction with denominator one.
    pub fn from_integer(numerator: Integer) -> Self {
        Self {
            numerator,
            denominator: Natural::from(1),
        }
    }

    /// The reduced numerator.
    pub fn numerator(&self) -> Integer {
        self.numerator.clone()
    }
    /// The positive reduced denominator.
    pub fn denominator(&self) -> Natural {
        self.denominator.clone()
    }
}

/// Embed a natural number in the integers.
pub fn natural_to_integer(value: Natural) -> Integer {
    Integer::from(value)
}
/// The natural number zero.
pub fn zero_natural() -> Natural {
    Natural::from(0)
}
/// Add one to a natural number.
#[inline]
pub fn successor_natural(value: Natural) -> Natural {
    add_natural(value, Natural::from(1))
}
/// Subtract one, returning zero at zero.
#[inline]
pub fn predecessor_natural(value: Natural) -> Natural {
    subtract_natural(value, Natural::from(1))
}
/// Add exact natural numbers.
#[inline]
pub fn add_natural(left: Natural, right: Natural) -> Natural {
    match (left.0, right.0) {
        (Magnitude::Small(left), Magnitude::Small(right)) => match left.checked_add(right) {
            Some(sum) => Natural::from(sum),
            None => Natural(Magnitude::Big(BigUint::from(left) + right)),
        },
        (Magnitude::Big(left), Magnitude::Small(right))
        | (Magnitude::Small(right), Magnitude::Big(left)) => Natural(Magnitude::Big(left + right)),
        (Magnitude::Big(left), Magnitude::Big(right)) => Natural(Magnitude::Big(left + right)),
    }
}
/// Subtract natural numbers, truncating at zero.
#[inline]
pub fn subtract_natural(left: Natural, right: Natural) -> Natural {
    match (left.0, right.0) {
        (Magnitude::Small(left), Magnitude::Small(right)) => {
            Natural::from(left.saturating_sub(right))
        }
        (Magnitude::Small(_), Magnitude::Big(_)) => zero_natural(),
        (Magnitude::Big(left), Magnitude::Small(right)) => Natural::from_big(left - right),
        (Magnitude::Big(left), Magnitude::Big(right)) => {
            if left < right {
                zero_natural()
            } else {
                Natural::from_big(left - right)
            }
        }
    }
}
/// Multiply exact natural numbers.
#[inline]
pub fn multiply_natural(left: Natural, right: Natural) -> Natural {
    match (left.0, right.0) {
        (Magnitude::Small(left), Magnitude::Small(right)) => match left.checked_mul(right) {
            Some(product) => Natural::from(product),
            None => Natural(Magnitude::Big(BigUint::from(left) * right)),
        },
        (Magnitude::Big(left), Magnitude::Small(right))
        | (Magnitude::Small(right), Magnitude::Big(left)) => Natural::from_big(left * right),
        (Magnitude::Big(left), Magnitude::Big(right)) => Natural(Magnitude::Big(left * right)),
    }
}
/// Compare natural numbers for equality, borrowing them.
#[inline]
pub fn equal_natural(left: &Natural, right: &Natural) -> bool {
    left == right
}
/// Test the nonstrict order on natural numbers, borrowing them.
#[inline]
pub fn less_equal_natural(left: &Natural, right: &Natural) -> bool {
    left <= right
}
/// Quotient and remainder; division by zero gives quotient zero and the input remainder.
#[inline]
pub fn divide_remainder_natural(left: Natural, right: Natural) -> (Natural, Natural) {
    match (left.0, right.0) {
        (left, Magnitude::Small(0)) => (zero_natural(), Natural(left)),
        (Magnitude::Small(left), Magnitude::Small(right)) => {
            (Natural::from(left / right), Natural::from(left % right))
        }
        (Magnitude::Small(left), Magnitude::Big(_)) => (zero_natural(), Natural::from(left)),
        (Magnitude::Big(left), Magnitude::Small(right)) => {
            let (quotient, remainder) = left.div_rem(&BigUint::from(right));
            (Natural::from_big(quotient), Natural::from_big(remainder))
        }
        (Magnitude::Big(left), Magnitude::Big(right)) => {
            let (quotient, remainder) = left.div_rem(&right);
            (Natural::from_big(quotient), Natural::from_big(remainder))
        }
    }
}
/// Parse a nonnegative decimal value, returning `None` for invalid input.
pub fn natural_of_decimal(text: &str) -> Option<Natural> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    match text.parse::<u64>() {
        Ok(value) => Some(Natural::from(value)),
        Err(_) => BigUint::parse_bytes(text.as_bytes(), 10).map(Natural::from_big),
    }
}
/// Construct a validated decimal literal emitted by the generator.
///
/// The input contract is a nonempty string containing only decimal digits.
/// Untrusted input should use [`natural_of_decimal`] instead.
pub fn natural_literal(text: &str) -> Natural {
    natural_of_decimal(text).expect("a generated natural literal contains decimal digits")
}
/// Construct a generated literal small enough for a native integer, without
/// parsing.
#[inline]
pub fn natural_of_small(value: u64) -> Natural {
    Natural::from(value)
}
/// The natural modulo two to the 64: its native reading into fixed-width
/// storage.
pub fn natural_low_bits(value: Natural) -> u64 {
    match value.0 {
        Magnitude::Small(value) => value,
        Magnitude::Big(value) => value.iter_u64_digits().next().unwrap_or(0),
    }
}
/// The natural as an index into a vector, or `None` when it exceeds
/// `usize::MAX`, so that no vector has an entry there.
#[inline]
pub fn natural_index(value: &Natural) -> Option<usize> {
    value.to_u64().and_then(|value| usize::try_from(value).ok())
}
/// The natural an index into a vector denotes.
#[inline]
pub fn natural_of_index(index: usize) -> Natural {
    Natural::from(index as u64)
}
/// Integer addition.
#[inline]
pub fn add_integer(left: Integer, right: Integer) -> Integer {
    match (left.0, right.0) {
        (Value::Small(left), Value::Small(right)) => match left.checked_add(right) {
            Some(sum) => Integer::from(sum),
            None => Integer(Value::Big(BigInt::from(left) + right)),
        },
        (Value::Big(left), Value::Small(right)) | (Value::Small(right), Value::Big(left)) => {
            Integer::from_big(left + right)
        }
        (Value::Big(left), Value::Big(right)) => Integer::from_big(left + right),
    }
}
/// Integer multiplication.
#[inline]
pub fn multiply_integer(left: Integer, right: Integer) -> Integer {
    match (left.0, right.0) {
        (Value::Small(left), Value::Small(right)) => match left.checked_mul(right) {
            Some(product) => Integer::from(product),
            None => Integer(Value::Big(BigInt::from(left) * right)),
        },
        (Value::Big(left), Value::Small(right)) | (Value::Small(right), Value::Big(left)) => {
            Integer::from_big(left * right)
        }
        (Value::Big(left), Value::Big(right)) => Integer::from_big(left * right),
    }
}
/// Integer negation.
#[inline]
pub fn negate_integer(value: Integer) -> Integer {
    match value.0 {
        Value::Small(value) => match value.checked_neg() {
            Some(negation) => Integer::from(negation),
            None => Integer(Value::Big(-BigInt::from(value))),
        },
        Value::Big(value) => Integer::from_big(-value),
    }
}

/// The integer zero.
pub fn zero_integer() -> Integer {
    Integer::from(0i64)
}

/// The integer one.
pub fn one_integer() -> Integer {
    Integer::from(1i64)
}

/// Exact equality of arbitrary-precision integers.
#[inline]
pub fn equal_integer(left: Integer, right: Integer) -> bool {
    left == right
}

/// The nonnegative magnitude of an arbitrary-precision integer.
pub fn magnitude_integer(value: Integer) -> Natural {
    match value.0 {
        Value::Small(value) => Natural::from(value.unsigned_abs()),
        Value::Big(value) => Natural::from_big(value.magnitude().clone()),
    }
}

/// The natural part of an arbitrary-precision integer: the integer itself
/// when it is nonnegative, and zero otherwise.
pub fn natural_part_integer(value: Integer) -> Natural {
    if value.is_negative() {
        zero_natural()
    } else {
        magnitude_integer(value)
    }
}

/// Simultaneously compute the total Euclidean quotient and remainder.
///
/// At divisor zero this returns `(0, dividend)`. Otherwise the result satisfies
/// `dividend = divisor * quotient + remainder` and
/// `0 <= remainder < abs(divisor)`. Inline operands divide natively unless
/// the quotient overflows, as `i64::MIN / -1` does.
fn euclidean_division(left: Integer, right: Integer) -> (Integer, Integer) {
    if right.is_zero() {
        return (zero_integer(), left);
    }
    if let (Value::Small(a), Value::Small(b)) = (&left.0, &right.0) {
        if let (Some(quotient), Some(remainder)) =
            (a.checked_div_euclid(*b), a.checked_rem_euclid(*b))
        {
            return (Integer::from(quotient), Integer::from(remainder));
        }
    }
    let (left, right) = (left.into_bigint(), right.into_bigint());
    let negative_divisor = right.sign() == Sign::Minus;
    let divisor = right.abs();
    let (quotient, remainder) = left.div_mod_floor(&divisor);
    (
        Integer::from_big(if negative_divisor {
            -quotient
        } else {
            quotient
        }),
        Integer::from_big(remainder),
    )
}

/// The total Euclidean quotient; see [`euclidean_remainder_integer`].
pub fn euclidean_quotient_integer(left: Integer, right: Integer) -> Integer {
    euclidean_division(left, right).0
}

/// The total Euclidean remainder. At divisor zero it is the dividend;
/// otherwise it is nonnegative and strictly below the divisor's magnitude.
pub fn euclidean_remainder_integer(left: Integer, right: Integer) -> Integer {
    euclidean_division(left, right).1
}

/// Simultaneously compute the total floored quotient and remainder.
///
/// At divisor zero this returns `(0, dividend)`. A positive divisor has a
/// nonnegative remainder below it; a negative divisor has a nonpositive
/// remainder strictly above it. Inline operands divide natively, truncating
/// and then correcting a remainder whose sign is not the divisor's.
fn floored_division(left: Integer, right: Integer) -> (Integer, Integer) {
    if let (Value::Small(a), Value::Small(b)) = (&left.0, &right.0) {
        if let (Some(quotient), Some(remainder)) = (a.checked_div(*b), a.checked_rem(*b)) {
            return if remainder != 0 && (remainder < 0) != (*b < 0) {
                (Integer::from(quotient - 1), Integer::from(remainder + b))
            } else {
                (Integer::from(quotient), Integer::from(remainder))
            };
        }
    }
    if !right.is_negative() {
        euclidean_division(left, right)
    } else {
        let (quotient, remainder) = euclidean_division(-left, -right);
        (quotient, -remainder)
    }
}

/// The total floored quotient; see [`floored_remainder_integer`].
pub fn floored_quotient_integer(left: Integer, right: Integer) -> Integer {
    floored_division(left, right).0
}

/// The total floored remainder, whose sign follows the divisor.
pub fn floored_remainder_integer(left: Integer, right: Integer) -> Integer {
    floored_division(left, right).1
}

/// Exact nonstrict comparison of arbitrary-precision integers.
#[inline]
pub fn less_equal_integer(left: Integer, right: Integer) -> bool {
    left <= right
}

/// The rational of the Graded representative pair
/// `(numerator, denominator_code)`, `numerator / (denominator_code + 1)`,
/// as the source quotient projection takes it.
pub fn of_representative(representative: (Integer, Natural)) -> Rational {
    let (numerator, denominator_code) = representative;
    Rational::from_representative(numerator, denominator_code)
}

/// The rational number zero.
pub fn zero() -> Rational {
    Rational::from_integer(zero_integer())
}

/// The rational number one.
pub fn one() -> Rational {
    Rational::from_integer(one_integer())
}

/// Add two exact rational numbers.
#[inline]
pub fn add(left: Rational, right: Rational) -> Rational {
    if let (Some((a, b)), Some((c, d))) = (left.small_parts(), right.small_parts()) {
        // Each cross product is below 2^127 in magnitude; their sum is tested,
        // and so kept above -2^127.
        let (b_wide, d_wide) = (b as i128, d as i128);
        if let Some(numerator) = (a * d_wide)
            .checked_add(c * b_wide)
            .filter(|sum| *sum != i128::MIN)
        {
            return Rational::wide(numerator, b * d);
        }
    }
    let ((a, b), (c, d)) = (left.big_parts(), right.big_parts());
    let numerator = a * BigInt::from(d.clone()) + c * BigInt::from(b.clone());
    Rational::reduce(numerator, b * d).expect("a product of positive denominators is positive")
}

/// Multiply two exact rational numbers.
#[inline]
pub fn multiply(left: Rational, right: Rational) -> Rational {
    if let (Some((a, b)), Some((c, d))) = (left.small_parts(), right.small_parts()) {
        return Rational::wide(a * c, b * d);
    }
    let ((a, b), (c, d)) = (left.big_parts(), right.big_parts());
    Rational::reduce(a * c, b * d).expect("a product of positive denominators is positive")
}

/// Negate an exact rational number.
#[inline]
pub fn negate(value: Rational) -> Rational {
    Rational {
        numerator: negate_integer(value.numerator),
        denominator: value.denominator,
    }
}

/// Subtract the second exact rational number from the first.
#[inline]
pub fn subtract(left: Rational, right: Rational) -> Rational {
    add(left, negate(right))
}

/// Compare exact rational values without rounding.
#[inline]
pub fn compare(left: &Rational, right: &Rational) -> Ordering {
    if let (Some((a, b)), Some((c, d))) = (left.small_parts(), right.small_parts()) {
        return (a * d as i128).cmp(&(c * b as i128));
    }
    (left.numerator.to_bigint() * BigInt::from(right.denominator.to_biguint()))
        .cmp(&(right.numerator.to_bigint() * BigInt::from(left.denominator.to_biguint())))
}

/// Equality of exact rational values.
#[inline]
pub fn equal(left: Rational, right: Rational) -> bool {
    left == right
}
/// Strict order on exact rational values.
#[inline]
pub fn less(left: Rational, right: Rational) -> bool {
    compare(&left, &right) == Ordering::Less
}
/// Nonstrict order on exact rational values.
#[inline]
pub fn less_equal(left: Rational, right: Rational) -> bool {
    compare(&left, &right) != Ordering::Greater
}

/// The reciprocal, with Graded's total convention that zero maps to zero.
/// The parts of a reduced fraction stay coprime when exchanged.
pub fn reciprocal(value: Rational) -> Rational {
    if value.numerator.is_zero() {
        return Rational::from_integer(zero_integer());
    }
    let negative = value.numerator.is_negative();
    let numerator = Integer::from(value.denominator);
    Rational {
        numerator: if negative {
            negate_integer(numerator)
        } else {
            numerator
        },
        denominator: magnitude_integer(value.numerator),
    }
}

/// Divide with Graded's total convention: division by zero returns zero.
pub fn divide(left: Rational, right: Rational) -> Rational {
    multiply(left, reciprocal(right))
}

/// The greatest integer at most a rational.
pub fn floor(value: Rational) -> Integer {
    floored_quotient_integer(value.numerator, Integer::from(value.denominator))
}

/// The reduced code of a rational: its numerator and the predecessor of its
/// positive denominator, in lowest terms, as the source quotient codes it.
pub fn lowest_code(value: Rational) -> (Integer, Natural) {
    let code = predecessor_natural(value.denominator);
    (value.numerator, code)
}

/// A rational in lowest terms: every runtime rational is reduced already.
pub fn in_lowest_terms(value: Rational) -> Rational {
    value
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::One;
    fn fraction(n: i64, d: u64) -> Rational {
        Rational::new(Integer::from(n), Natural::from(d)).unwrap()
    }
    fn n(value: u64) -> Natural {
        natural_of_small(value)
    }
    #[test]
    fn indices_are_the_naturals_below_the_address_space() {
        assert_eq!(natural_index(&n(0)), Some(0));
        assert_eq!(natural_index(&n(7)), Some(7));
        let largest = natural_of_index(usize::MAX);
        assert_eq!(natural_index(&largest), Some(usize::MAX));
        assert_eq!(natural_index(&successor_natural(largest)), None);
        assert_eq!(
            natural_index(&natural_literal("18446744073709551616")),
            None
        );
        assert_eq!(natural_of_index(12), n(12));
    }
    #[test]
    fn natural_arithmetic_is_total_and_unbounded() {
        let big =
            natural_of_decimal("10000000000000000000000000000000000000000000000000000").unwrap();
        assert!(natural_of_decimal("-1").is_none());
        assert!(natural_of_decimal("").is_none());
        assert_eq!(natural_of_decimal("008"), Some(n(8)));
        assert_eq!(natural_literal("008"), n(8));
        assert_eq!(
            natural_of_small(u64::MAX),
            natural_literal("18446744073709551615")
        );
        assert_eq!(natural_low_bits(n(300)), 300);
        assert_eq!(natural_low_bits(natural_literal("18446744073709551617")), 1);
        assert_eq!(natural_low_bits(zero_natural()), 0);
        assert_eq!(subtract_natural(n(2), n(3)), zero_natural());
        assert_eq!(predecessor_natural(zero_natural()), zero_natural());
        assert_eq!(
            subtract_natural(big.clone(), n(1)).into_biguint(),
            big.to_biguint() - 1u8
        );
        assert_eq!(
            multiply_natural(big.clone(), n(3)).into_biguint(),
            big.to_biguint() * 3u8
        );
        assert_eq!(
            divide_remainder_natural(big.clone(), zero_natural()),
            (zero_natural(), big.clone())
        );
        assert_eq!(divide_remainder_natural(n(13), n(5)), (n(2), n(3)));
        assert!(less_equal_natural(&big, &successor_natural(big.clone())));
        assert!(equal_natural(&zero_natural(), &n(0)));
        assert_eq!(add_natural(n(1), n(1)), n(2));
        assert_eq!(
            big.to_string(),
            "10000000000000000000000000000000000000000000000000000"
        );
        assert_eq!(format!("{:?}", n(42)), "42");
    }

    /// Deterministic samples concentrated around the 2^64 boundary, where
    /// the inline and arbitrary-precision representations meet.
    fn boundary_samples() -> Vec<BigUint> {
        let limit = BigUint::from(u64::MAX) + 1u8;
        let mut samples: Vec<BigUint> = Vec::new();
        for centre in [
            BigUint::zero(),
            BigUint::from(1u64 << 32),
            BigUint::from(1u64 << 63),
            limit.clone(),
            limit.clone() * 2u8,
            limit.clone() * &limit,
        ] {
            for offset in 0u8..4 {
                samples.push(&centre + offset);
                if centre >= BigUint::from(offset) {
                    samples.push(&centre - offset);
                }
            }
        }
        // A fixed xorshift sequence adds spread without a test dependency.
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..64 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            samples.push(BigUint::from(state));
            samples.push(BigUint::from(state) + &limit);
            samples.push(BigUint::from(state >> 40));
        }
        samples
    }

    /// The canonical-representation invariant: a value is inline exactly
    /// when it fits a `u64`.
    fn canonical(value: &Natural) -> bool {
        match &value.0 {
            Magnitude::Small(_) => true,
            Magnitude::Big(big) => u64::try_from(big).is_err(),
        }
    }

    #[test]
    fn natural_operations_agree_with_biguint_at_the_boundary() {
        let samples = boundary_samples();
        for left in &samples {
            let a = Natural::from(left.clone());
            assert!(canonical(&a));
            assert_eq!(a.to_biguint(), *left);
            assert_eq!(a.to_string(), left.to_string());
            assert_eq!(natural_literal(&left.to_string()), a);
            assert_eq!(
                natural_low_bits(a.clone()),
                left.iter_u64_digits().next().unwrap_or(0)
            );
            let successor = successor_natural(a.clone());
            assert!(canonical(&successor));
            assert_eq!(successor.into_biguint(), left + 1u8);
            let predecessor = predecessor_natural(a.clone());
            assert!(canonical(&predecessor));
            let expected = if left.is_zero() {
                BigUint::zero()
            } else {
                left - 1u8
            };
            assert_eq!(predecessor.into_biguint(), expected);
            for right in &samples {
                let b = Natural::from(right.clone());
                let results = [
                    (add_natural(a.clone(), b.clone()), left + right),
                    (
                        subtract_natural(a.clone(), b.clone()),
                        if left < right {
                            BigUint::zero()
                        } else {
                            left - right
                        },
                    ),
                    (multiply_natural(a.clone(), b.clone()), left * right),
                ];
                for (result, expected) in results {
                    assert!(canonical(&result));
                    assert_eq!(result.into_biguint(), expected);
                }
                let (quotient, remainder) = divide_remainder_natural(a.clone(), b.clone());
                assert!(canonical(&quotient) && canonical(&remainder));
                let expected = if right.is_zero() {
                    (BigUint::zero(), left.clone())
                } else {
                    left.div_rem(right)
                };
                assert_eq!(
                    (quotient.into_biguint(), remainder.into_biguint()),
                    expected
                );
                assert_eq!(equal_natural(&a, &b), left == right);
                assert_eq!(less_equal_natural(&a, &b), left <= right);
                assert_eq!(a.cmp(&b), left.cmp(right));
            }
        }
    }
    #[test]
    fn integer_order_is_exact() {
        let big = Integer::from(BigInt::one() << 200);
        assert!(less_equal_integer(-big.clone(), zero_integer()));
        assert!(less_equal_integer(big.clone(), big.clone()));
        assert!(!less_equal_integer(big.clone(), -big));
    }
    #[test]
    fn integer_primitives_are_total_exact_and_unbounded() {
        let big = Integer::from(BigInt::one() << 200);
        assert_eq!(zero_integer(), Integer::from(0));
        assert_eq!(one_integer(), Integer::from(1));
        assert!(equal_integer(big.clone(), big.clone()));
        assert!(!equal_integer(big.clone(), -big.clone()));
        assert_eq!(
            magnitude_integer(-big.clone()).into_biguint(),
            big.to_bigint().magnitude().clone()
        );
        assert_eq!(
            natural_part_integer(big.clone()).into_biguint(),
            big.to_bigint().magnitude().clone()
        );
        assert_eq!(natural_part_integer(-big.clone()), zero_natural());
        let seven_halves = fraction(14, 4);
        assert_eq!(floor(seven_halves.clone()), Integer::from(3));
        assert_eq!(floor(negate(seven_halves.clone())), Integer::from(-4));
        assert_eq!(
            lowest_code(seven_halves.clone()),
            (Integer::from(7), Natural::from(1))
        );
        assert_eq!(in_lowest_terms(seven_halves.clone()), seven_halves);

        for dividend in [-13, -7, -1, 0, 1, 7, 13] {
            for divisor in [-5, -2, -1, 0, 1, 2, 5] {
                let a = Integer::from(dividend);
                let b = Integer::from(divisor);
                let eq = euclidean_quotient_integer(a.clone(), b.clone());
                let er = euclidean_remainder_integer(a.clone(), b.clone());
                let fq = floored_quotient_integer(a.clone(), b.clone());
                let fr = floored_remainder_integer(a.clone(), b.clone());
                assert_eq!(a, b.clone() * eq.clone() + er.clone());
                assert_eq!(a, b.clone() * fq.clone() + fr.clone());
                if divisor == 0 {
                    assert_eq!(eq, zero_integer());
                    assert_eq!(fq, zero_integer());
                    assert_eq!(er, a);
                    assert_eq!(fr, a);
                } else {
                    let magnitude = Integer::from(magnitude_integer(b.clone()));
                    assert!(er >= zero_integer() && er < magnitude);
                    if divisor > 0 {
                        assert!(fr >= zero_integer() && fr < b);
                    } else {
                        assert!(fr <= zero_integer() && fr > b);
                    }
                }
            }
        }
    }
    /// Deterministic integers concentrated around the `i64` boundaries,
    /// where the inline and arbitrary-precision representations meet, and
    /// around the square root of the largest inline value, where products
    /// begin to overflow.
    fn signed_samples() -> Vec<BigInt> {
        let mut samples: Vec<BigInt> = Vec::new();
        for centre in [
            BigInt::zero(),
            BigInt::from(7),
            BigInt::from(1i64 << 31),
            BigInt::from(3_037_000_499i64),
            BigInt::from(1i64 << 32),
            BigInt::from(1i64 << 62),
            BigInt::from(i64::MAX),
            BigInt::from(i64::MAX) * 2,
            BigInt::one() << 128,
        ] {
            for offset in -2i64..=2 {
                let near = &centre + offset;
                samples.push(-&near);
                samples.push(near);
            }
        }
        let mut state: u64 = 0x2545_f491_4f6c_dd1d;
        for index in 0..48 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let value = state as i64;
            samples.push(BigInt::from(match index % 3 {
                0 => value >> 32,
                1 => value >> 1,
                _ => value,
            }));
        }
        samples
    }

    /// The canonical-representation invariant: a value is inline exactly
    /// when it fits an `i64`.
    fn canonical_integer(value: &Integer) -> bool {
        match &value.0 {
            Value::Small(_) => true,
            Value::Big(big) => i64::try_from(big).is_err(),
        }
    }

    #[test]
    fn integer_operations_agree_with_bigint_at_the_boundary() {
        let samples = signed_samples();
        let agree = |result: Integer, expected: BigInt| {
            assert!(canonical_integer(&result));
            assert_eq!(result.into_bigint(), expected);
        };
        for left in &samples {
            let a = Integer::from(left.clone());
            assert!(canonical_integer(&a));
            assert_eq!(a.to_string(), left.to_string());
            assert_eq!(left.to_string().parse::<Integer>().unwrap(), a);
            agree(negate_integer(a.clone()), -left);
            assert_eq!(
                magnitude_integer(a.clone()).into_biguint(),
                left.magnitude().clone()
            );
            for right in &samples {
                let b = Integer::from(right.clone());
                agree(add_integer(a.clone(), b.clone()), left + right);
                agree(multiply_integer(a.clone(), b.clone()), left * right);
                assert_eq!(equal_integer(a.clone(), b.clone()), left == right);
                assert_eq!(less_equal_integer(a.clone(), b.clone()), left <= right);
                assert_eq!(a.cmp(&b), left.cmp(right));
                let (euclidean, floored) = if right.is_zero() {
                    let total = (BigInt::zero(), left.clone());
                    (total.clone(), total)
                } else {
                    let (quotient, remainder) = left.div_mod_floor(&right.abs());
                    let quotient = if right.is_negative() {
                        -quotient
                    } else {
                        quotient
                    };
                    ((quotient, remainder), left.div_mod_floor(right))
                };
                agree(
                    euclidean_quotient_integer(a.clone(), b.clone()),
                    euclidean.0,
                );
                agree(
                    euclidean_remainder_integer(a.clone(), b.clone()),
                    euclidean.1,
                );
                agree(floored_quotient_integer(a.clone(), b.clone()), floored.0);
                agree(floored_remainder_integer(a.clone(), b.clone()), floored.1);
            }
        }
    }
    /// A rational's canonical parts as arbitrary-precision values.
    fn parts(value: &Rational) -> (BigInt, BigUint) {
        (value.numerator.to_bigint(), value.denominator.to_biguint())
    }

    /// The reduced arbitrary-precision fraction, computed independently.
    fn lowest(numerator: BigInt, denominator: BigUint) -> (BigInt, BigUint) {
        let common = numerator.magnitude().gcd(&denominator);
        (
            numerator / BigInt::from(common.clone()),
            denominator / common,
        )
    }

    #[test]
    fn rational_operations_agree_with_bigint_at_the_boundary() {
        let two = BigInt::from(2);
        let mut numerators = vec![BigInt::zero()];
        for magnitude in [
            BigInt::one(),
            BigInt::from(7),
            BigInt::from(1i64 << 31),
            BigInt::from(i64::MAX),
            two.pow(63),
            BigInt::from(u64::MAX),
            two.pow(64),
            two.pow(64) + 1,
            two.pow(127),
            two.pow(128),
        ] {
            numerators.push(-&magnitude);
            numerators.push(magnitude);
        }
        let denominators: Vec<BigUint> = [
            BigInt::one(),
            two.clone(),
            BigInt::from(3),
            BigInt::from(1i64 << 32),
            BigInt::from(i64::MAX),
            two.pow(63),
            BigInt::from(u64::MAX),
            two.pow(64),
            two.pow(64) + 1,
            two.pow(128),
        ]
        .iter()
        .map(|value| value.magnitude().clone())
        .collect();
        let mut values = Vec::new();
        for numerator in &numerators {
            for denominator in &denominators {
                let value = Rational::new(
                    Integer::from(numerator.clone()),
                    Natural::from(denominator.clone()),
                )
                .unwrap();
                assert!(canonical_integer(&value.numerator) && canonical(&value.denominator));
                assert_eq!(
                    parts(&value),
                    lowest(numerator.clone(), denominator.clone())
                );
                values.push(value);
            }
        }
        for left in &values {
            let (a, b) = parts(left);
            for right in &values {
                let (c, d) = parts(right);
                let sum = add(left.clone(), right.clone());
                let product = multiply(left.clone(), right.clone());
                for result in [&sum, &product] {
                    assert!(canonical_integer(&result.numerator) && canonical(&result.denominator));
                }
                let (bi, di) = (BigInt::from(b.clone()), BigInt::from(d.clone()));
                assert_eq!(parts(&sum), lowest(&a * &di + &c * &bi, &b * &d));
                assert_eq!(parts(&product), lowest(&a * &c, &b * &d));
                assert_eq!(compare(left, right), (&a * &di).cmp(&(&c * &bi)));
                assert_eq!(equal(left.clone(), right.clone()), (&a, &b) == (&c, &d));
            }
            let inverse = reciprocal(left.clone());
            if a.is_zero() {
                assert_eq!(inverse, zero());
            } else {
                let numerator = BigInt::from(b.clone()) * a.signum();
                assert_eq!(parts(&inverse), lowest(numerator, a.magnitude().clone()));
            }
            assert_eq!(parts(&negate(left.clone())), (-&a, b.clone()));
            assert_eq!(
                floor(left.clone()).into_bigint(),
                a.div_floor(&BigInt::from(b))
            );
        }
    }

    #[test]
    fn normalization_and_denominator_invariants() {
        assert_eq!(fraction(-6, 9), fraction(-2, 3));
        assert_eq!(fraction(0, 17).denominator(), n(1));
        assert!(Rational::new(one_integer(), zero_natural()).is_none());
        assert_eq!(
            Rational::from_representative(Integer::from(-2), n(2)),
            fraction(-2, 3)
        );
    }
    #[test]
    fn arithmetic_and_zero_division() {
        assert_eq!(add(fraction(-2, 3), fraction(5, 7)), fraction(1, 21));
        assert_eq!(multiply(fraction(-2, 3), fraction(5, 7)), fraction(-10, 21));
        assert_eq!(
            subtract(fraction(12, 11), fraction(13, 9)),
            fraction(-35, 99)
        );
        assert_eq!(divide(fraction(1, 2), fraction(-3, 5)), fraction(-5, 6));
        assert_eq!(divide(fraction(1, 2), fraction(0, 1)), fraction(0, 1));
        assert_eq!(reciprocal(fraction(0, 1)), fraction(0, 1));
        assert_eq!(compare(&fraction(-1, 3), &fraction(-1, 4)), Ordering::Less);
    }
    #[test]
    fn arithmetic_exceeds_machine_integer_range() {
        let big: Integer = "10000000000000000000000000000000000000000000000000000"
            .parse()
            .unwrap();
        let product = multiply(Rational::from_integer(big.clone()), fraction(3, 2));
        assert_eq!(product.numerator().into_bigint(), big.into_bigint() / 2 * 3);
        assert_eq!(product.denominator(), n(1));
    }
}
