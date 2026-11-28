module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.box11434_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.box11434_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.box11434_12_gram42

/-! # Gram checks for row 11434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_12_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (99827378051376) box11434_12_gram2 box11434_12_gram33
private theorem box11434_12_gram1_checked : box11434_12_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram1_run box11434_12_gram1_left_eq box11434_12_gram1_right_eq box11434_12_gram2_checked box11434_12_gram33_checked

def box11434_12_gram0 : Tree 12 := .split 7 0x213086baa9b89372b07260723270 5 6 (112755368637840) box11434_12_gram1 box11434_12_gram42
private theorem box11434_12_gram0_checked : box11434_12_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_start = true :=
  Tree.checkToFrom_split_eq box11434_12_gram0_run box11434_12_gram0_left_eq box11434_12_gram0_right_eq box11434_12_gram1_checked box11434_12_gram42_checked

def box11434_12 : CoherenceTree 12 := .box box11434_12_gram0

theorem box11434_12_checked : box11434_12.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11434_12_gram0)
    box11434_12_start_eq box11434_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
