module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.box27702_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.box27702_8_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.box27702_8_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.box27702_8_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.box27702_8_gram86

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_8_gram47 : Tree 12 := .split 2 0x61b8b041 3 11 (-86859456768118) box27702_8_gram48 box27702_8_gram75
private theorem box27702_8_gram47_checked : box27702_8_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram47_run box27702_8_gram47_left_eq box27702_8_gram47_right_eq box27702_8_gram48_checked box27702_8_gram75_checked

def box27702_8_gram35 : Tree 12 := .split 0 0x0 1 11 (64183298507282) box27702_8_gram36 box27702_8_gram47
private theorem box27702_8_gram35_checked : box27702_8_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram35_run box27702_8_gram35_left_eq box27702_8_gram35_right_eq box27702_8_gram36_checked box27702_8_gram47_checked

def box27702_8_gram1 : Tree 12 := .split 0 0x0 3 11 (-126943906612381) box27702_8_gram2 box27702_8_gram35
private theorem box27702_8_gram1_checked : box27702_8_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram1_run box27702_8_gram1_left_eq box27702_8_gram1_right_eq box27702_8_gram2_checked box27702_8_gram35_checked

def box27702_8_gram0 : Tree 12 := .split 14 0xb296321092b6b29692b6b2962130321092b6b29692b6b296b386b041 1 11 (106135562616473) box27702_8_gram1 box27702_8_gram86
private theorem box27702_8_gram0_checked : box27702_8_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_start = true :=
  Tree.checkToFrom_split_eq box27702_8_gram0_run box27702_8_gram0_left_eq box27702_8_gram0_right_eq box27702_8_gram1_checked box27702_8_gram86_checked

def box27702_8 : CoherenceTree 12 := .box box27702_8_gram0

theorem box27702_8_checked : box27702_8.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27702_8_gram0)
    box27702_8_start_eq box27702_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
