module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.box30129_4_gram116

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_4_gram4 : Tree 12 := .split 2 0x85baba85 4 5 (68282247473649) box30129_4_gram5 box30129_4_gram18
private theorem box30129_4_gram4_checked : box30129_4_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram4_run box30129_4_gram4_left_eq box30129_4_gram4_right_eq box30129_4_gram5_checked box30129_4_gram18_checked

def box30129_4_gram3 : Tree 12 := .split 0 0x0 5 8 (-81027817457450) box30129_4_gram4 box30129_4_gram39
private theorem box30129_4_gram3_checked : box30129_4_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram3_run box30129_4_gram3_left_eq box30129_4_gram3_right_eq box30129_4_gram4_checked box30129_4_gram39_checked

def box30129_4_gram2 : Tree 12 := .split 1 0xb495 2 8 (-129687539653021) box30129_4_gram3 box30129_4_gram44
private theorem box30129_4_gram2_checked : box30129_4_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram2_run box30129_4_gram2_left_eq box30129_4_gram2_right_eq box30129_4_gram3_checked box30129_4_gram44_checked

def box30129_4_gram1 : Tree 12 := .split 0 0x0 4 5 (114066519206825) box30129_4_gram2 box30129_4_gram63
private theorem box30129_4_gram1_checked : box30129_4_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram1_run box30129_4_gram1_left_eq box30129_4_gram1_right_eq box30129_4_gram2_checked box30129_4_gram63_checked

def box30129_4_gram0 : Tree 12 := .split 3 0x85ba82b565b2 2 8 (-53740016632864) box30129_4_gram1 box30129_4_gram116
private theorem box30129_4_gram0_checked : box30129_4_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_start = true :=
  Tree.checkToFrom_split_eq box30129_4_gram0_run box30129_4_gram0_left_eq box30129_4_gram0_right_eq box30129_4_gram1_checked box30129_4_gram116_checked

def box30129_4 : CoherenceTree 12 := .box box30129_4_gram0

theorem box30129_4_checked : box30129_4.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30129_4_gram0)
    box30129_4_start_eq box30129_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
