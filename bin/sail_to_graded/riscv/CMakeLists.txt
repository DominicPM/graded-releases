cmake_minimum_required(VERSION 3.20)
project(GradedRiscvConfigurations NONE)

# Use upstream's complete configuration matrix and substitutions. No copied
# JSON template or emulator/compiler build is needed to prepare Sail inputs.
set(SAIL_RISCV_SOURCE "${CMAKE_CURRENT_SOURCE_DIR}/../../../_build/sail-riscv/source"
    CACHE PATH "Clean checkout of the pinned Sail RISC-V model")
get_filename_component(SAIL_RISCV_SOURCE "${SAIL_RISCV_SOURCE}" REALPATH)
find_package(Git REQUIRED)
execute_process(COMMAND "${GIT_EXECUTABLE}" -C "${SAIL_RISCV_SOURCE}" rev-parse HEAD
    RESULT_VARIABLE revision_status OUTPUT_VARIABLE revision OUTPUT_STRIP_TRAILING_WHITESPACE)
if(NOT revision_status EQUAL 0 OR
   NOT revision STREQUAL "76f1ce3c184797178864b9869963e8b44465889e")
    message(FATAL_ERROR "SAIL_RISCV_SOURCE must be the pinned Sail RISC-V revision 76f1ce3c184797178864b9869963e8b44465889e")
endif()
execute_process(COMMAND "${GIT_EXECUTABLE}" -C "${SAIL_RISCV_SOURCE}" status --porcelain --untracked-files=normal
    RESULT_VARIABLE status_result OUTPUT_VARIABLE changes OUTPUT_STRIP_TRAILING_WHITESPACE)
if(NOT status_result EQUAL 0 OR NOT changes STREQUAL "")
    message(FATAL_ERROR "SAIL_RISCV_SOURCE must be an unmodified checkout")
endif()

set(CMAKE_INSTALL_DATADIR share)
add_subdirectory("${SAIL_RISCV_SOURCE}/config" config)
