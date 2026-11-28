module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.box11434_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.box11434_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.box11434_15_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.box11434_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.box11434_15_gram42

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_15_gram4 : Tree 12 := .split 0 0x0 5 9 (64566672515088) box11434_15_gram5 box11434_15_gram20
private theorem box11434_15_gram4_checked : box11434_15_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram4_run box11434_15_gram4_left_eq box11434_15_gram4_right_eq box11434_15_gram5_checked box11434_15_gram20_checked

def box11434_15_gram2 : Tree 12 := .split 0 0x0 5 6 (70677948787448) box11434_15_gram3 box11434_15_gram4
private theorem box11434_15_gram2_checked : box11434_15_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram2_run box11434_15_gram2_left_eq box11434_15_gram2_right_eq box11434_15_gram3_checked box11434_15_gram4_checked

def box11434_15_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (99256973076574) box11434_15_gram2 box11434_15_gram35
private theorem box11434_15_gram1_checked : box11434_15_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram1_run box11434_15_gram1_left_eq box11434_15_gram1_right_eq box11434_15_gram2_checked box11434_15_gram35_checked

def box11434_15_gram0 : Tree 12 := .split 7 0x213032707032327086baa9b86072 5 6 (111479525621294) box11434_15_gram1 box11434_15_gram42
private theorem box11434_15_gram0_checked : box11434_15_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_start = true :=
  Tree.checkToFrom_split_eq box11434_15_gram0_run box11434_15_gram0_left_eq box11434_15_gram0_right_eq box11434_15_gram1_checked box11434_15_gram42_checked

def box11434_15 : CoherenceTree 12 := .box box11434_15_gram0

theorem box11434_15_checked : box11434_15.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11434_15_gram0)
    box11434_15_start_eq box11434_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
