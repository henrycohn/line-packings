module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.box29424_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.box29424_4_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.box29424_4_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.box29424_4_gram34

/-! # Gram checks for row 29424 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_4_gram7 : Tree 12 := .split 1 0x3240 0 8 (160725866627471) box29424_4_gram8 box29424_4_gram17
private theorem box29424_4_gram7_checked : box29424_4_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box29424_4_gram7_run box29424_4_gram7_left_eq box29424_4_gram7_right_eq box29424_4_gram8_checked box29424_4_gram17_checked

def box29424_4_gram6 : Tree 12 := .split 0 0x0 2 4 (-101809194821288) box29424_4_gram7 box29424_4_gram34
private theorem box29424_4_gram6_checked : box29424_4_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_4_gram6_run box29424_4_gram6_left_eq box29424_4_gram6_right_eq box29424_4_gram7_checked box29424_4_gram34_checked

def box29424_4_gram0 : Tree 12 := .split 2 0x71407130 0 8 (115816670581766) box29424_4_gram1 box29424_4_gram6
private theorem box29424_4_gram0_checked : box29424_4_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_start = true :=
  Tree.checkToFrom_split_eq box29424_4_gram0_run box29424_4_gram0_left_eq box29424_4_gram0_right_eq box29424_4_gram1_checked box29424_4_gram6_checked

def box29424_4 : CoherenceTree 12 := .box box29424_4_gram0

theorem box29424_4_checked : box29424_4.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29424_4_gram0)
    box29424_4_start_eq box29424_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
