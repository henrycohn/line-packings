module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.box11434_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.box11434_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14.box11434_14_gram40

/-! # Gram checks for row 11434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_14_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (99469294016995) box11434_14_gram2 box11434_14_gram33
private theorem box11434_14_gram1_checked : box11434_14_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_14_gram1_run box11434_14_gram1_left_eq box11434_14_gram1_right_eq box11434_14_gram2_checked box11434_14_gram33_checked

def box11434_14_gram0 : Tree 12 := .split 6 0x213086baa9b8937260723270 5 6 (111912034337225) box11434_14_gram1 box11434_14_gram40
private theorem box11434_14_gram0_checked : box11434_14_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_14_start = true :=
  Tree.checkToFrom_split_eq box11434_14_gram0_run box11434_14_gram0_left_eq box11434_14_gram0_right_eq box11434_14_gram1_checked box11434_14_gram40_checked

def box11434_14 : CoherenceTree 12 := .box box11434_14_gram0

theorem box11434_14_checked : box11434_14.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11434_14_gram0)
    box11434_14_start_eq box11434_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
