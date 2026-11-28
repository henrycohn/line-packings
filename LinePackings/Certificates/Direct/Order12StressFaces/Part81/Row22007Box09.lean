module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.box22007_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.box22007_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.box22007_9_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.box22007_9_gram36

/-! # Gram checks for row 22007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_9_gram16 : Tree 12 := .split 0 0x0 1 2 (83508573126456) box22007_9_gram17 box22007_9_gram36
private theorem box22007_9_gram16_checked : box22007_9_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram16_run box22007_9_gram16_left_eq box22007_9_gram16_right_eq box22007_9_gram17_checked box22007_9_gram36_checked

def box22007_9_gram2 : Tree 12 := .split 4 0x2153213032102153 0 7 (168525597977532) box22007_9_gram3 box22007_9_gram16
private theorem box22007_9_gram2_checked : box22007_9_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram2_run box22007_9_gram2_left_eq box22007_9_gram2_right_eq box22007_9_gram3_checked box22007_9_gram16_checked

def box22007_9_gram0 : Tree 12 := .split 2 0x85312130 0 7 (129568953747224) box22007_9_gram1 box22007_9_gram2
private theorem box22007_9_gram0_checked : box22007_9_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_start = true :=
  Tree.checkToFrom_split_eq box22007_9_gram0_run box22007_9_gram0_left_eq box22007_9_gram0_right_eq box22007_9_gram1_checked box22007_9_gram2_checked

def box22007_9 : CoherenceTree 12 := .box box22007_9_gram0

theorem box22007_9_checked : box22007_9.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22007_9_gram0)
    box22007_9_start_eq box22007_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
