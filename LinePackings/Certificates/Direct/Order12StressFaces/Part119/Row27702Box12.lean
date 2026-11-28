module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.box27702_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.box27702_12_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.box27702_12_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.box27702_12_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.box27702_12_gram94

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_12_gram51 : Tree 12 := .split 1 0xb041 3 11 (-89529301071551) box27702_12_gram52 box27702_12_gram79
private theorem box27702_12_gram51_checked : box27702_12_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram51_run box27702_12_gram51_left_eq box27702_12_gram51_right_eq box27702_12_gram52_checked box27702_12_gram79_checked

def box27702_12_gram33 : Tree 12 := .split 3 0x849343b998b3 1 11 (66671194156144) box27702_12_gram34 box27702_12_gram51
private theorem box27702_12_gram33_checked : box27702_12_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram33_run box27702_12_gram33_left_eq box27702_12_gram33_right_eq box27702_12_gram34_checked box27702_12_gram51_checked

def box27702_12_gram1 : Tree 12 := .split 0 0x0 3 11 (-129216384023914) box27702_12_gram2 box27702_12_gram33
private theorem box27702_12_gram1_checked : box27702_12_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram1_run box27702_12_gram1_left_eq box27702_12_gram1_right_eq box27702_12_gram2_checked box27702_12_gram33_checked

def box27702_12_gram0 : Tree 12 := .split 8 0xb29692b6b2962130321092b6b296b041 1 11 (106754226827830) box27702_12_gram1 box27702_12_gram94
private theorem box27702_12_gram0_checked : box27702_12_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_start = true :=
  Tree.checkToFrom_split_eq box27702_12_gram0_run box27702_12_gram0_left_eq box27702_12_gram0_right_eq box27702_12_gram1_checked box27702_12_gram94_checked

def box27702_12 : CoherenceTree 12 := .box box27702_12_gram0

theorem box27702_12_checked : box27702_12.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27702_12_gram0)
    box27702_12_start_eq box27702_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
