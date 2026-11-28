module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.box21932_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.box21932_9_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.box21932_9_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.box21932_9_gram52

/-! # Gram checks for row 21932 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_9_gram15 : Tree 12 := .split 0 0x0 1 2 (83628593936031) box21932_9_gram16 box21932_9_gram35
private theorem box21932_9_gram15_checked : box21932_9_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram15_run box21932_9_gram15_left_eq box21932_9_gram15_right_eq box21932_9_gram16_checked box21932_9_gram35_checked

def box21932_9_gram14 : Tree 12 := .split 0 0x0 2 4 (-64957496653424) box21932_9_gram15 box21932_9_gram52
private theorem box21932_9_gram14_checked : box21932_9_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram14_run box21932_9_gram14_left_eq box21932_9_gram14_right_eq box21932_9_gram15_checked box21932_9_gram52_checked

def box21932_9_gram0 : Tree 12 := .split 1 0x8531 2 4 (-106597586444933) box21932_9_gram1 box21932_9_gram14
private theorem box21932_9_gram0_checked : box21932_9_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_start = true :=
  Tree.checkToFrom_split_eq box21932_9_gram0_run box21932_9_gram0_left_eq box21932_9_gram0_right_eq box21932_9_gram1_checked box21932_9_gram14_checked

def box21932_9 : CoherenceTree 12 := .box box21932_9_gram0

theorem box21932_9_checked : box21932_9.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21932_9_gram0)
    box21932_9_start_eq box21932_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
