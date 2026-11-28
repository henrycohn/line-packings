module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Catalogue geometry on 10-line indices 2560 through 3071

-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.Order10
open Census.PackedDisk

def modes5 : Array ℕ := #[
  0x6db61805c8230db8db6db6c08e491b6db00301b8247020db8c06d86dc70489892391b71b91b0c36d800011c91c6e411b,
  0x1b0186c40c30036c324b61b8db6db6db0dc6c46db6db6006c364b6db6db6db65b6c36d88cb6db6db8db60404b61b6db,
  0x20000000821860c9249092e300000091b0048001000000000000000000000030d812300011c9230c92cb6dc6cb0092cb,
  0x25b85b6000000048dc60000000060002000080001b80081c7246601186000808000000000000000000012492492c0008]

noncomputable def test5 (i : ℕ) := checkCode (N := 10) (by decide) (entry tab10 i) (codeAt modes5 (i % 512))

private theorem run0 : Between test5 2560 2576 :=
  between_of_check (by decide +kernel)

private theorem run1 : Between test5 2576 2592 :=
  between_of_check (by decide +kernel)

private theorem run2 : Between test5 2592 2608 :=
  between_of_check (by decide +kernel)

private theorem run3 : Between test5 2608 2624 :=
  between_of_check (by decide +kernel)

private theorem run4 : Between test5 2624 2640 :=
  between_of_check (by decide +kernel)

private theorem run5 : Between test5 2640 2656 :=
  between_of_check (by decide +kernel)

private theorem run6 : Between test5 2656 2672 :=
  between_of_check (by decide +kernel)

private theorem run7 : Between test5 2672 2688 :=
  between_of_check (by decide +kernel)

private theorem run8 : Between test5 2688 2704 :=
  between_of_check (by decide +kernel)

private theorem run9 : Between test5 2704 2720 :=
  between_of_check (by decide +kernel)

private theorem run10 : Between test5 2720 2736 :=
  between_of_check (by decide +kernel)

private theorem run11 : Between test5 2736 2752 :=
  between_of_check (by decide +kernel)

private theorem run12 : Between test5 2752 2768 :=
  between_of_check (by decide +kernel)

private theorem run13 : Between test5 2768 2784 :=
  between_of_check (by decide +kernel)

private theorem run14 : Between test5 2784 2800 :=
  between_of_check (by decide +kernel)

private theorem run15 : Between test5 2800 2816 :=
  between_of_check (by decide +kernel)

private theorem run16 : Between test5 2816 2832 :=
  between_of_check (by decide +kernel)

private theorem run17 : Between test5 2832 2848 :=
  between_of_check (by decide +kernel)

private theorem run18 : Between test5 2848 2864 :=
  between_of_check (by decide +kernel)

private theorem run19 : Between test5 2864 2880 :=
  between_of_check (by decide +kernel)

private theorem run20 : Between test5 2880 2896 :=
  between_of_check (by decide +kernel)

private theorem run21 : Between test5 2896 2912 :=
  between_of_check (by decide +kernel)

private theorem run22 : Between test5 2912 2928 :=
  between_of_check (by decide +kernel)

private theorem run23 : Between test5 2928 2944 :=
  between_of_check (by decide +kernel)

private theorem run24 : Between test5 2944 2960 :=
  between_of_check (by decide +kernel)

private theorem run25 : Between test5 2960 2976 :=
  between_of_check (by decide +kernel)

private theorem run26 : Between test5 2976 2992 :=
  between_of_check (by decide +kernel)

private theorem run27 : Between test5 2992 3008 :=
  between_of_check (by decide +kernel)

private theorem run28 : Between test5 3008 3024 :=
  between_of_check (by decide +kernel)

private theorem run29 : Between test5 3024 3040 :=
  between_of_check (by decide +kernel)

private theorem run30 : Between test5 3040 3056 :=
  between_of_check (by decide +kernel)

private theorem run31 : Between test5 3056 3072 :=
  between_of_check (by decide +kernel)

theorem part5 : Between test5 2560 3072 :=
  (Between.join (Between.join (Between.join (Between.join (Between.join run0 run1) (Between.join run2 run3)) (Between.join (Between.join run4 run5) (Between.join run6 run7))) (Between.join (Between.join (Between.join run8 run9) (Between.join run10 run11)) (Between.join (Between.join run12 run13) (Between.join run14 run15)))) (Between.join (Between.join (Between.join (Between.join run16 run17) (Between.join run18 run19)) (Between.join (Between.join run20 run21) (Between.join run22 run23))) (Between.join (Between.join (Between.join run24 run25) (Between.join run26 run27)) (Between.join (Between.join run28 run29) (Between.join run30 run31)))))

end LinePackings.Certificates.GeometryTables.Order10
