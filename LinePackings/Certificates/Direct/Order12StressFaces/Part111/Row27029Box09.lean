module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.box27029_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.box27029_9_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.box27029_9_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.box27029_9_gram72

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_9_gram44 : Tree 12 := .split 0 0x0 1 11 (164371163757248) box27029_9_gram45 box27029_9_gram72
private theorem box27029_9_gram44_checked : box27029_9_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram44_run box27029_9_gram44_left_eq box27029_9_gram44_right_eq box27029_9_gram45_checked box27029_9_gram72_checked

def box27029_9_gram42 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-76852480779378) box27029_9_gram43 box27029_9_gram44
private theorem box27029_9_gram42_checked : box27029_9_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_9_gram42_run box27029_9_gram42_left_eq box27029_9_gram42_right_eq box27029_9_gram43_checked box27029_9_gram44_checked

def box27029_9_gram0 : Tree 12 := .split 8 0x5410502121505021a3b5b35261528271 1 11 (121260085306656) box27029_9_gram1 box27029_9_gram42
private theorem box27029_9_gram0_checked : box27029_9_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_start = true :=
  Tree.checkToFrom_split_eq box27029_9_gram0_run box27029_9_gram0_left_eq box27029_9_gram0_right_eq box27029_9_gram1_checked box27029_9_gram42_checked

def box27029_9 : CoherenceTree 12 := .box box27029_9_gram0

theorem box27029_9_checked : box27029_9.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27029_9_gram0)
    box27029_9_start_eq box27029_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
