module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.box21891_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06.box21891_6_gram10

/-! # Gram checks for row 21891 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_6_gram0 : Tree 12 := .split 1 0x8531 2 4 (-106233196289839) box21891_6_gram1 box21891_6_gram10
private theorem box21891_6_gram0_checked : box21891_6_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_6_start = true :=
  Tree.checkToFrom_split_eq box21891_6_gram0_run box21891_6_gram0_left_eq box21891_6_gram0_right_eq box21891_6_gram1_checked box21891_6_gram10_checked

def box21891_6 : CoherenceTree 12 := .box box21891_6_gram0

theorem box21891_6_checked : box21891_6.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21891_6_gram0)
    box21891_6_start_eq box21891_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
