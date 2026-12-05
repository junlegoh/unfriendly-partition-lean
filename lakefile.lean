import Lake
open Lake DSL

package «unfriendly-partition»
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
@[default_target] lean_lib DirectTest
lean_lib Challenge
lean_lib Solution
