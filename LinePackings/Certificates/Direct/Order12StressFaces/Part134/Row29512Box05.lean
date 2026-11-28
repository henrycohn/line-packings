module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.box29512_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05.box29512_5_gram32

/-! # Gram checks for row 29512 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_5_gram0 : Tree 12 := .split 10 0xa740213054a3a043953142703270734071407310 4 8 (-112494026408898) box29512_5_gram1 box29512_5_gram32
private theorem box29512_5_gram0_checked : box29512_5_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_5_start = true :=
  Tree.checkToFrom_split_eq box29512_5_gram0_run box29512_5_gram0_left_eq box29512_5_gram0_right_eq box29512_5_gram1_checked box29512_5_gram32_checked

def box29512_5 : CoherenceTree 12 := .box box29512_5_gram0

theorem box29512_5_checked : box29512_5.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29512_5_gram0)
    box29512_5_start_eq box29512_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
