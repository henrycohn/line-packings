module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.box11986_11_gram62

/-! # Gram checks for row 11986 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_11_gram23 : Tree 12 := .split 0 0x0 0 10 (99937482243308) box11986_11_gram24 box11986_11_gram33
private theorem box11986_11_gram23_checked : box11986_11_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram23_run box11986_11_gram23_left_eq box11986_11_gram23_right_eq box11986_11_gram24_checked box11986_11_gram33_checked

def box11986_11_gram52 : Tree 12 := .split 0 0x0 0 10 (172126570095574) box11986_11_gram53 box11986_11_gram62
private theorem box11986_11_gram52_checked : box11986_11_gram52.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram52_run box11986_11_gram52_left_eq box11986_11_gram52_right_eq box11986_11_gram53_checked box11986_11_gram62_checked

def box11986_11_gram22 : Tree 12 := .split 2 0x81707053 0 10 (136032026169441) box11986_11_gram23 box11986_11_gram52
private theorem box11986_11_gram22_checked : box11986_11_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram22_run box11986_11_gram22_left_eq box11986_11_gram22_right_eq box11986_11_gram23_checked box11986_11_gram52_checked

def box11986_11_gram10 : Tree 12 := .split 0 0x0 0 5 (103237246826086) box11986_11_gram11 box11986_11_gram22
private theorem box11986_11_gram10_checked : box11986_11_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram10_run box11986_11_gram10_left_eq box11986_11_gram10_right_eq box11986_11_gram11_checked box11986_11_gram22_checked

def box11986_11_gram0 : Tree 12 := .split 8 0x2130a0533270b5a8a38551737053b072 0 10 (63842938317176) box11986_11_gram1 box11986_11_gram10
private theorem box11986_11_gram0_checked : box11986_11_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_start = true :=
  Tree.checkToFrom_split_eq box11986_11_gram0_run box11986_11_gram0_left_eq box11986_11_gram0_right_eq box11986_11_gram1_checked box11986_11_gram10_checked

def box11986_11 : CoherenceTree 12 := .box box11986_11_gram0

theorem box11986_11_checked : box11986_11.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11986_11_gram0)
    box11986_11_start_eq box11986_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
