module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.box30129_7_gram118

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_7_gram4 : Tree 12 := .split 2 0x85baba85 4 5 (70838004121503) box30129_7_gram5 box30129_7_gram16
private theorem box30129_7_gram4_checked : box30129_7_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram4_run box30129_7_gram4_left_eq box30129_7_gram4_right_eq box30129_7_gram5_checked box30129_7_gram16_checked

def box30129_7_gram3 : Tree 12 := .split 0 0x0 5 8 (-82930053760888) box30129_7_gram4 box30129_7_gram35
private theorem box30129_7_gram3_checked : box30129_7_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram3_run box30129_7_gram3_left_eq box30129_7_gram3_right_eq box30129_7_gram4_checked box30129_7_gram35_checked

def box30129_7_gram2 : Tree 12 := .split 0 0x0 2 8 (-132992895615605) box30129_7_gram3 box30129_7_gram46
private theorem box30129_7_gram2_checked : box30129_7_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram2_run box30129_7_gram2_left_eq box30129_7_gram2_right_eq box30129_7_gram3_checked box30129_7_gram46_checked

def box30129_7_gram1 : Tree 12 := .split 0 0x0 4 5 (116139792878994) box30129_7_gram2 box30129_7_gram69
private theorem box30129_7_gram1_checked : box30129_7_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram1_run box30129_7_gram1_left_eq box30129_7_gram1_right_eq box30129_7_gram2_checked box30129_7_gram69_checked

def box30129_7_gram0 : Tree 12 := .split 3 0x85ba82b565b2 2 8 (-59242420837234) box30129_7_gram1 box30129_7_gram118
private theorem box30129_7_gram0_checked : box30129_7_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_start = true :=
  Tree.checkToFrom_split_eq box30129_7_gram0_run box30129_7_gram0_left_eq box30129_7_gram0_right_eq box30129_7_gram1_checked box30129_7_gram118_checked

def box30129_7 : CoherenceTree 12 := .box box30129_7_gram0

theorem box30129_7_checked : box30129_7.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30129_7_gram0)
    box30129_7_start_eq box30129_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
