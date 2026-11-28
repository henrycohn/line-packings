module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.box7225_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.box7225_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.box7225_4_gram4

/-! # Gram checks for row 7225 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box7225_4_gram2 : Tree 12 := .split 20 0x32108261726121303210b28682613261213032103261213032108265326121303210326121303210 3 10 (-109656843957217) box7225_4_gram3 box7225_4_gram4
private theorem box7225_4_gram2_checked : box7225_4_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram2_run box7225_4_gram2_left_eq box7225_4_gram2_right_eq box7225_4_gram3_checked box7225_4_gram4_checked

def box7225_4_gram0 : Tree 12 := .split 12 0x326121303210506232612130b586b0837263658232614031 3 5 (-111770001300544) box7225_4_gram1 box7225_4_gram2
private theorem box7225_4_gram0_checked : box7225_4_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_start = true :=
  Tree.checkToFrom_split_eq box7225_4_gram0_run box7225_4_gram0_left_eq box7225_4_gram0_right_eq box7225_4_gram1_checked box7225_4_gram2_checked

def box7225_4 : CoherenceTree 12 := .box box7225_4_gram0

theorem box7225_4_checked : box7225_4.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box7225_4_gram0)
    box7225_4_start_eq box7225_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
