module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.box29424_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.box29424_3_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.box29424_3_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.box29424_3_gram32

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_3_gram7 : Tree 12 := .split 3 0x602121743240 0 8 (159639015268696) box29424_3_gram8 box29424_3_gram17
private theorem box29424_3_gram7_checked : box29424_3_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram7_run box29424_3_gram7_left_eq box29424_3_gram7_right_eq box29424_3_gram8_checked box29424_3_gram17_checked

def box29424_3_gram6 : Tree 12 := .split 0 0x0 2 4 (-101662979667132) box29424_3_gram7 box29424_3_gram32
private theorem box29424_3_gram6_checked : box29424_3_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram6_run box29424_3_gram6_left_eq box29424_3_gram6_right_eq box29424_3_gram7_checked box29424_3_gram32_checked

def box29424_3_gram0 : Tree 12 := .split 3 0x427071407130 0 8 (114012403771147) box29424_3_gram1 box29424_3_gram6
private theorem box29424_3_gram0_checked : box29424_3_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_start = true :=
  Tree.checkToFrom_split_eq box29424_3_gram0_run box29424_3_gram0_left_eq box29424_3_gram0_right_eq box29424_3_gram1_checked box29424_3_gram6_checked

def box29424_3 : CoherenceTree 12 := .box box29424_3_gram0

theorem box29424_3_checked : box29424_3.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29424_3_gram0)
    box29424_3_start_eq box29424_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
