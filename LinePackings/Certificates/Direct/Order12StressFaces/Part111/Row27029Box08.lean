module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.box27029_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.box27029_8_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box08.box27029_8_gram40

/-! # Gram checks for row 27029 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_8_gram38 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-77387052255186) box27029_8_gram39 box27029_8_gram40
private theorem box27029_8_gram38_checked : box27029_8_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_8_gram38_run box27029_8_gram38_left_eq box27029_8_gram38_right_eq box27029_8_gram39_checked box27029_8_gram40_checked

def box27029_8_gram0 : Tree 12 := .split 7 0x5410321050212150b35270528271 1 11 (119987440105612) box27029_8_gram1 box27029_8_gram38
private theorem box27029_8_gram0_checked : box27029_8_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_8_start = true :=
  Tree.checkToFrom_split_eq box27029_8_gram0_run box27029_8_gram0_left_eq box27029_8_gram0_right_eq box27029_8_gram1_checked box27029_8_gram38_checked

def box27029_8 : CoherenceTree 12 := .box box27029_8_gram0

theorem box27029_8_checked : box27029_8.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27029_8_gram0)
    box27029_8_start_eq box27029_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
