module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.box11986_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.box11986_8_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.box11986_8_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.box11986_8_gram38

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_8_gram18 : Tree 12 := .split 3 0x817050877053 0 10 (133777499562586) box11986_8_gram19 box11986_8_gram38
private theorem box11986_8_gram18_checked : box11986_8_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram18_run box11986_8_gram18_left_eq box11986_8_gram18_right_eq box11986_8_gram19_checked box11986_8_gram38_checked

def box11986_8_gram8 : Tree 12 := .split 0 0x0 0 5 (103801037745386) box11986_8_gram9 box11986_8_gram18
private theorem box11986_8_gram8_checked : box11986_8_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram8_run box11986_8_gram8_left_eq box11986_8_gram8_right_eq box11986_8_gram9_checked box11986_8_gram18_checked

def box11986_8_gram0 : Tree 12 := .split 7 0x2130a053b5a8a38551735073b072 0 10 (60442192824264) box11986_8_gram1 box11986_8_gram8
private theorem box11986_8_gram0_checked : box11986_8_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_start = true :=
  Tree.checkToFrom_split_eq box11986_8_gram0_run box11986_8_gram0_left_eq box11986_8_gram0_right_eq box11986_8_gram1_checked box11986_8_gram8_checked

def box11986_8 : CoherenceTree 12 := .box box11986_8_gram0

theorem box11986_8_checked : box11986_8.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11986_8_gram0)
    box11986_8_start_eq box11986_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
