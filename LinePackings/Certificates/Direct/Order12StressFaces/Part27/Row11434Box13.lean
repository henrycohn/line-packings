module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.box11434_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13.box11434_13_gram42

/-! # Gram checks for row 11434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_13_gram0 : Tree 12 := .split 6 0x213086baa9b8937260723270 5 6 (112337282663606) box11434_13_gram1 box11434_13_gram42
private theorem box11434_13_gram0_checked : box11434_13_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_13_start = true :=
  Tree.checkToFrom_split_eq box11434_13_gram0_run box11434_13_gram0_left_eq box11434_13_gram0_right_eq box11434_13_gram1_checked box11434_13_gram42_checked

def box11434_13 : CoherenceTree 12 := .box box11434_13_gram0

theorem box11434_13_checked : box11434_13.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11434_13_gram0)
    box11434_13_start_eq box11434_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
