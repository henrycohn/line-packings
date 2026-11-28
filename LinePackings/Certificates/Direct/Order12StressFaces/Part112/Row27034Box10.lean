module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram367
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.box27034_10_gram436

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_10_gram5 : Tree 12 := .split 0 0x0 4 6 (-116128698489512) box27034_10_gram6 box27034_10_gram81
private theorem box27034_10_gram5_checked : box27034_10_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram5_run box27034_10_gram5_left_eq box27034_10_gram5_right_eq box27034_10_gram6_checked box27034_10_gram81_checked

def box27034_10_gram1 : Tree 12 := .split 0 0x0 0 11 (-73489340991223) box27034_10_gram2 box27034_10_gram5
private theorem box27034_10_gram1_checked : box27034_10_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram1_run box27034_10_gram1_left_eq box27034_10_gram1_right_eq box27034_10_gram2_checked box27034_10_gram5_checked

def box27034_10_gram223 : Tree 12 := .split 1 0x6120 4 6 (-116128698489512) box27034_10_gram224 box27034_10_gram303
private theorem box27034_10_gram223_checked : box27034_10_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram223_run box27034_10_gram223_left_eq box27034_10_gram223_right_eq box27034_10_gram224_checked box27034_10_gram303_checked

def box27034_10_gram133 : Tree 12 := .split 0 0x0 0 6 (116128698489512) box27034_10_gram134 box27034_10_gram223
private theorem box27034_10_gram133_checked : box27034_10_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram133_run box27034_10_gram133_left_eq box27034_10_gram133_right_eq box27034_10_gram134_checked box27034_10_gram223_checked

def box27034_10_gram366 : Tree 12 := .split 0 0x0 0 6 (116128698489512) box27034_10_gram367 box27034_10_gram436
private theorem box27034_10_gram366_checked : box27034_10_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram366_run box27034_10_gram366_left_eq box27034_10_gram366_right_eq box27034_10_gram367_checked box27034_10_gram436_checked

def box27034_10_gram132 : Tree 12 := .split 0 0x0 0 11 (114071338412775) box27034_10_gram133 box27034_10_gram366
private theorem box27034_10_gram132_checked : box27034_10_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram132_run box27034_10_gram132_left_eq box27034_10_gram132_right_eq box27034_10_gram133_checked box27034_10_gram366_checked

def box27034_10_gram0 : Tree 12 := .split 11 0x32104230213032102130321021303210b05121303210 0 11 (20290998710776) box27034_10_gram1 box27034_10_gram132
private theorem box27034_10_gram0_checked : box27034_10_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_start = true :=
  Tree.checkToFrom_split_eq box27034_10_gram0_run box27034_10_gram0_left_eq box27034_10_gram0_right_eq box27034_10_gram1_checked box27034_10_gram132_checked

def box27034_10 : CoherenceTree 12 := .box box27034_10_gram0

theorem box27034_10_checked : box27034_10.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27034_10_gram0)
    box27034_10_start_eq box27034_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
