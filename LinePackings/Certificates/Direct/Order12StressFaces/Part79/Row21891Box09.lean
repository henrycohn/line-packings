module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.box21891_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.box21891_9_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.box21891_9_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09.box21891_9_gram42

/-! # Gram checks for row 21891 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_9_gram11 : Tree 12 := .split 0 0x0 1 2 (83628593936031) box21891_9_gram12 box21891_9_gram29
private theorem box21891_9_gram11_checked : box21891_9_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_9_gram11_run box21891_9_gram11_left_eq box21891_9_gram11_right_eq box21891_9_gram12_checked box21891_9_gram29_checked

def box21891_9_gram10 : Tree 12 := .split 0 0x0 2 4 (-64957496653424) box21891_9_gram11 box21891_9_gram42
private theorem box21891_9_gram10_checked : box21891_9_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_9_gram10_run box21891_9_gram10_left_eq box21891_9_gram10_right_eq box21891_9_gram11_checked box21891_9_gram42_checked

def box21891_9_gram0 : Tree 12 := .split 2 0x95628531 2 4 (-106597586444933) box21891_9_gram1 box21891_9_gram10
private theorem box21891_9_gram0_checked : box21891_9_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_9_start = true :=
  Tree.checkToFrom_split_eq box21891_9_gram0_run box21891_9_gram0_left_eq box21891_9_gram0_right_eq box21891_9_gram1_checked box21891_9_gram10_checked

def box21891_9 : CoherenceTree 12 := .box box21891_9_gram0

theorem box21891_9_checked : box21891_9.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21891_9_gram0)
    box21891_9_start_eq box21891_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
