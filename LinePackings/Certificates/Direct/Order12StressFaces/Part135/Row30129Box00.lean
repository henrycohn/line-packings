module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.box30129_0_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.box30129_0_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.box30129_0_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.box30129_0_gram94

/-! # Gram checks for row 30129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_0_gram2 : Tree 12 := .split 1 0x4295 2 8 (-125473212053849) box30129_0_gram3 box30129_0_gram34
private theorem box30129_0_gram2_checked : box30129_0_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram2_run box30129_0_gram2_left_eq box30129_0_gram2_right_eq box30129_0_gram3_checked box30129_0_gram34_checked

def box30129_0_gram1 : Tree 12 := .split 0 0x0 4 5 (111320701832466) box30129_0_gram2 box30129_0_gram49
private theorem box30129_0_gram1_checked : box30129_0_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram1_run box30129_0_gram1_left_eq box30129_0_gram1_right_eq box30129_0_gram2_checked box30129_0_gram49_checked

def box30129_0_gram0 : Tree 12 := .split 4 0x85ba82b581a465b2 2 8 (-46789105062252) box30129_0_gram1 box30129_0_gram94
private theorem box30129_0_gram0_checked : box30129_0_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_start = true :=
  Tree.checkToFrom_split_eq box30129_0_gram0_run box30129_0_gram0_left_eq box30129_0_gram0_right_eq box30129_0_gram1_checked box30129_0_gram94_checked

def box30129_0 : CoherenceTree 12 := .box box30129_0_gram0

theorem box30129_0_checked : box30129_0.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30129_0_gram0)
    box30129_0_start_eq box30129_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
