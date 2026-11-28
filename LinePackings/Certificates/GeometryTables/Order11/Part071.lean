module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 36352 through 36863

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes71 : Array ℕ := #[
  0x800000024900004000000904004100920c2080012010490482082490490080080080410412412082082081418012412,
  0x69349241b49a6c06db61b6db4da4d86c309b6c00db6d36db6d861b6db6000db49b0c04db01b0db6db0036d8602090402,
  0x4024000020026800d049249a0930930c36d26c349000049269b6c049369349b6db6db6d369b6db6d848209b4d26db6da,
  0x24120834924104120000820920920125100800926934124026926024c24920926924924924904100824934104104c2]

noncomputable def test71 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes71 (i % 512))

private theorem run0 : Between test71 36352 36368 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test71 36368 36384 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test71 36384 36400 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test71 36400 36416 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test71 36416 36432 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test71 36432 36448 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test71 36448 36464 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test71 36464 36480 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test71 36480 36496 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test71 36496 36512 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test71 36512 36528 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test71 36528 36544 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test71 36544 36560 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test71 36560 36576 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test71 36576 36592 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test71 36592 36608 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test71 36608 36624 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test71 36624 36640 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test71 36640 36656 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test71 36656 36672 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test71 36672 36688 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test71 36688 36704 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test71 36704 36720 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test71 36720 36736 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test71 36736 36752 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test71 36752 36768 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test71 36768 36784 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test71 36784 36800 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test71 36800 36816 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test71 36816 36832 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test71 36832 36848 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test71 36848 36864 :=
  between_of_check (by decide +kernel)

theorem part71 : Between test71 36352 36864 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
