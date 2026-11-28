module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.box29512_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.box29512_4_gram28

/-! # Gram checks for row 29512 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_4_gram0 : Tree 12 := .split 10 0xa740213054a3a043753142703270734071407310 4 8 (-111770001300544) box29512_4_gram1 box29512_4_gram28
private theorem box29512_4_gram0_checked : box29512_4_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_start = true :=
  Tree.checkToFrom_split_eq box29512_4_gram0_run box29512_4_gram0_left_eq box29512_4_gram0_right_eq box29512_4_gram1_checked box29512_4_gram28_checked

def box29512_4 : CoherenceTree 12 := .box box29512_4_gram0

theorem box29512_4_checked : box29512_4.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29512_4_gram0)
    box29512_4_start_eq box29512_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
