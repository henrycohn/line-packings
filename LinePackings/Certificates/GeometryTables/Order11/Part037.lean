module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 18944 through 19455

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes37 : Array ℕ := #[
  0x4da49369b49a4da6d34db4da6c365925b2932000d269a4db0d965b6c06da69b40008249349249b4034926d049269b698,
  0xdb0c841268268a6020d809b29a6c82124d34834d00430124c924924849808369a4024124d249369b49b6d34d26d2492,
  0x49248824a4934c249249b4d24934d26926926d34d34d24d34d269a6d808324b2930830c301b0492c02d2249243209601,
  0x64024b0db49249929348b4da69a4106d34830000db21869a6936c269a48320841048269341a4936912d961b49b61a692]

noncomputable def test37 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes37 (i % 512))

private theorem run0 : Between test37 18944 18960 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test37 18960 18976 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test37 18976 18992 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test37 18992 19008 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test37 19008 19024 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test37 19024 19040 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test37 19040 19056 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test37 19056 19072 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test37 19072 19088 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test37 19088 19104 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test37 19104 19120 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test37 19120 19136 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test37 19136 19152 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test37 19152 19168 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test37 19168 19184 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test37 19184 19200 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test37 19200 19216 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test37 19216 19232 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test37 19232 19248 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test37 19248 19264 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test37 19264 19280 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test37 19280 19296 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test37 19296 19312 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test37 19312 19328 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test37 19328 19344 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test37 19344 19360 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test37 19360 19376 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test37 19376 19392 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test37 19392 19408 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test37 19408 19424 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test37 19424 19440 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test37 19440 19456 :=
  between_of_check (by decide +kernel)

theorem part37 : Between test37 18944 19456 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
