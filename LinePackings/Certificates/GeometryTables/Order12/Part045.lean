module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Catalogue geometry on 12-line indices 23040 through 23551

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order12
open Census.PackedDisk

def modes45 : Array ℕ := #[
  0xd349a4926d349b4e24924939239234c26936a491271b6da6a35128d38db6db6da4d36db6db6da4db6e36db6d26936db,
  0x92492492391b91c72491b91c92391c9246db6dc9238e492391c6dc6db6dc91c8e39224e24928a271a69249a49a4db71a,
  0x6dc8e48d38e29246d38dc9134908924a35249249249249249236db92371b9238e491c71c91b71c9247238e4923924924,
  0x82492492492492492492492491c9249249249249248e48e492492391c71289491492249a5128988d48a48947248e36da]

noncomputable def test45 (i : ℕ) := checkCode (N := 12) (by decide) (entry tab12 i) (codeAt modes45 (i % 512))

private theorem run0 : Between test45 23040 23056 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test45 23056 23072 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test45 23072 23088 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test45 23088 23104 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test45 23104 23120 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test45 23120 23136 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test45 23136 23152 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test45 23152 23168 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test45 23168 23184 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test45 23184 23200 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test45 23200 23216 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test45 23216 23232 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test45 23232 23248 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test45 23248 23264 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test45 23264 23280 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test45 23280 23296 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test45 23296 23312 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test45 23312 23328 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test45 23328 23344 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test45 23344 23360 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test45 23360 23376 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test45 23376 23392 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test45 23392 23408 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test45 23408 23424 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test45 23424 23440 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test45 23440 23456 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test45 23456 23472 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test45 23472 23488 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test45 23488 23504 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test45 23504 23520 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test45 23520 23536 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test45 23536 23552 :=
  between_of_check (by decide +kernel)

theorem part45 : Between test45 23040 23552 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order12
