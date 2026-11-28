module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.box11439_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.box11439_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.box11439_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.box11439_11_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.box11439_11_gram74

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_11_gram4 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box11439_11_gram5 box11439_11_gram30
private theorem box11439_11_gram4_checked : box11439_11_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram4_run box11439_11_gram4_left_eq box11439_11_gram4_right_eq box11439_11_gram5_checked box11439_11_gram30_checked

def box11439_11_gram3 : Tree 12 := .split 0 0x0 0 5 (113624103092562) box11439_11_gram4 box11439_11_gram53
private theorem box11439_11_gram3_checked : box11439_11_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram3_run box11439_11_gram3_left_eq box11439_11_gram3_right_eq box11439_11_gram4_checked box11439_11_gram53_checked

def box11439_11_gram1 : Tree 12 := .split 0 0x0 3 5 (-116026646068587) box11439_11_gram2 box11439_11_gram3
private theorem box11439_11_gram1_checked : box11439_11_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram1_run box11439_11_gram1_left_eq box11439_11_gram1_right_eq box11439_11_gram2_checked box11439_11_gram3_checked

def box11439_11_gram0 : Tree 12 := .split 6 0x403121304253637243713270 3 10 (-116858542213403) box11439_11_gram1 box11439_11_gram74
private theorem box11439_11_gram0_checked : box11439_11_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_start = true :=
  Tree.checkToFrom_split_eq box11439_11_gram0_run box11439_11_gram0_left_eq box11439_11_gram0_right_eq box11439_11_gram1_checked box11439_11_gram74_checked

def box11439_11 : CoherenceTree 12 := .box box11439_11_gram0

theorem box11439_11_checked : box11439_11.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11439_11_gram0)
    box11439_11_start_eq box11439_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
