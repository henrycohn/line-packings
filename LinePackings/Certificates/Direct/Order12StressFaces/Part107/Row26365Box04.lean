module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.box26365_4_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.box26365_4_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.box26365_4_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.box26365_4_gram58

/-! # Gram checks for row 26365 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_4_gram2 : Tree 12 := .split 3 0x843232402140 2 9 (-158702531986861) box26365_4_gram3 box26365_4_gram26
private theorem box26365_4_gram2_checked : box26365_4_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram2_run box26365_4_gram2_left_eq box26365_4_gram2_right_eq box26365_4_gram3_checked box26365_4_gram26_checked

def box26365_4_gram1 : Tree 12 := .split 0 0x0 2 4 (-110273766824022) box26365_4_gram2 box26365_4_gram39
private theorem box26365_4_gram1_checked : box26365_4_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram1_run box26365_4_gram1_left_eq box26365_4_gram1_right_eq box26365_4_gram2_checked box26365_4_gram39_checked

def box26365_4_gram0 : Tree 12 := .split 6 0xa39490436081526180618531 2 9 (-111770001300544) box26365_4_gram1 box26365_4_gram58
private theorem box26365_4_gram0_checked : box26365_4_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_start = true :=
  Tree.checkToFrom_split_eq box26365_4_gram0_run box26365_4_gram0_left_eq box26365_4_gram0_right_eq box26365_4_gram1_checked box26365_4_gram58_checked

def box26365_4 : CoherenceTree 12 := .box box26365_4_gram0

theorem box26365_4_checked : box26365_4.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26365_4_gram0)
    box26365_4_start_eq box26365_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
