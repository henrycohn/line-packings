module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.box27702_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.box27702_7_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.box27702_7_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.box27702_7_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.box27702_7_gram86

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_7_gram47 : Tree 12 := .split 1 0xb041 3 11 (-86196972300309) box27702_7_gram48 box27702_7_gram75
private theorem box27702_7_gram47_checked : box27702_7_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram47_run box27702_7_gram47_left_eq box27702_7_gram47_right_eq box27702_7_gram48_checked box27702_7_gram75_checked

def box27702_7_gram35 : Tree 12 := .split 1 0x43b9 1 11 (63557044113740) box27702_7_gram36 box27702_7_gram47
private theorem box27702_7_gram35_checked : box27702_7_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram35_run box27702_7_gram35_left_eq box27702_7_gram35_right_eq box27702_7_gram36_checked box27702_7_gram47_checked

def box27702_7_gram1 : Tree 12 := .split 0 0x0 3 11 (-126379104998198) box27702_7_gram2 box27702_7_gram35
private theorem box27702_7_gram1_checked : box27702_7_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram1_run box27702_7_gram1_left_eq box27702_7_gram1_right_eq box27702_7_gram2_checked box27702_7_gram35_checked

def box27702_7_gram0 : Tree 12 := .split 13 0xb296321092b6b2962130321092b6b296213092b6b296b386b041 1 11 (105967486754700) box27702_7_gram1 box27702_7_gram86
private theorem box27702_7_gram0_checked : box27702_7_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_start = true :=
  Tree.checkToFrom_split_eq box27702_7_gram0_run box27702_7_gram0_left_eq box27702_7_gram0_right_eq box27702_7_gram1_checked box27702_7_gram86_checked

def box27702_7 : CoherenceTree 12 := .box box27702_7_gram0

theorem box27702_7_checked : box27702_7.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27702_7_gram0)
    box27702_7_start_eq box27702_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
