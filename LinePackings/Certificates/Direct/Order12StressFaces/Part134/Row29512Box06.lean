module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.box29512_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.box29512_6_gram32

/-! # Gram checks for row 29512 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_6_gram0 : Tree 12 := .split 10 0xa740a98654a3a153a04342703270734071407310 4 8 (-113219021286511) box29512_6_gram1 box29512_6_gram32
private theorem box29512_6_gram0_checked : box29512_6_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_start = true :=
  Tree.checkToFrom_split_eq box29512_6_gram0_run box29512_6_gram0_left_eq box29512_6_gram0_right_eq box29512_6_gram1_checked box29512_6_gram32_checked

def box29512_6 : CoherenceTree 12 := .box box29512_6_gram0

theorem box29512_6_checked : box29512_6.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29512_6_gram0)
    box29512_6_start_eq box29512_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
