module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.box11434_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.box11434_11_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11.box11434_11_gram42

/-! # Gram checks for row 11434 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_11_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (99974321604685) box11434_11_gram2 box11434_11_gram33
private theorem box11434_11_gram1_checked : box11434_11_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_11_gram1_run box11434_11_gram1_left_eq box11434_11_gram1_right_eq box11434_11_gram2_checked box11434_11_gram33_checked

def box11434_11_gram0 : Tree 12 := .split 8 0x2130327086baa9b89372607270323270 5 6 (113166386034491) box11434_11_gram1 box11434_11_gram42
private theorem box11434_11_gram0_checked : box11434_11_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_11_start = true :=
  Tree.checkToFrom_split_eq box11434_11_gram0_run box11434_11_gram0_left_eq box11434_11_gram0_right_eq box11434_11_gram1_checked box11434_11_gram42_checked

def box11434_11 : CoherenceTree 12 := .box box11434_11_gram0

theorem box11434_11_checked : box11434_11.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11434_11_gram0)
    box11434_11_start_eq box11434_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
