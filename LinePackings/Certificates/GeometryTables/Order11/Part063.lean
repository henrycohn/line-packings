module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Catalogue geometry on 11-line indices 32256 through 32767

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order11
open Census.PackedDisk

def modes63 : Array ℕ := #[
  0x824924904d208269241041069241249269040260001249a48309b4d20d26d24db4000d34da4124930804d3080412692,
  0x49249249248049249269a4920926924d249041049249a4d34924984124c241041229009008001241000249a010490090,
  0x820924c24104104820db0134d04900934020100820124004904824924c2002018012492490292490490480000012492,
  0x4904924d04904934920020d269249249349201249a482082492480412412012083492080092402442484010492092082]

noncomputable def test63 (i : ℕ) := checkCode (N := 11) (by decide) (entry tab11 i) (codeAt modes63 (i % 512))

private theorem run0 : Between test63 32256 32272 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test63 32272 32288 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test63 32288 32304 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test63 32304 32320 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test63 32320 32336 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test63 32336 32352 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test63 32352 32368 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test63 32368 32384 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test63 32384 32400 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test63 32400 32416 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test63 32416 32432 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test63 32432 32448 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test63 32448 32464 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test63 32464 32480 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test63 32480 32496 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test63 32496 32512 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test63 32512 32528 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test63 32528 32544 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test63 32544 32560 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test63 32560 32576 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test63 32576 32592 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test63 32592 32608 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test63 32608 32624 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test63 32624 32640 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test63 32640 32656 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test63 32656 32672 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test63 32672 32688 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test63 32688 32704 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test63 32704 32720 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test63 32720 32736 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test63 32736 32752 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test63 32752 32768 :=
  between_of_check (by decide +kernel)

theorem part63 : Between test63 32256 32768 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order11
