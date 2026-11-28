module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.box11663_14_gram168

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_14_gram95 : Tree 12 := .split 3 0x90b6603232b0 3 11 (96485009565133) box11663_14_gram96 box11663_14_gram113
private theorem box11663_14_gram95_checked : box11663_14_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram95_run box11663_14_gram95_left_eq box11663_14_gram95_right_eq box11663_14_gram96_checked box11663_14_gram113_checked

def box11663_14_gram83 : Tree 12 := .split 1 0x96b8 0 11 (107175707698616) box11663_14_gram84 box11663_14_gram95
private theorem box11663_14_gram83_checked : box11663_14_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram83_run box11663_14_gram83_left_eq box11663_14_gram83_right_eq box11663_14_gram84_checked box11663_14_gram95_checked

def box11663_14_gram82 : Tree 12 := .split 0 0x0 8 11 (-72029283308754) box11663_14_gram83 box11663_14_gram126
private theorem box11663_14_gram82_checked : box11663_14_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram82_run box11663_14_gram82_left_eq box11663_14_gram82_right_eq box11663_14_gram83_checked box11663_14_gram126_checked

def box11663_14_gram56 : Tree 12 := .split 0 0x0 3 11 (73916127129659) box11663_14_gram57 box11663_14_gram82
private theorem box11663_14_gram56_checked : box11663_14_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram56_run box11663_14_gram56_left_eq box11663_14_gram56_right_eq box11663_14_gram57_checked box11663_14_gram82_checked

def box11663_14_gram55 : Tree 12 := .split 0 0x0 0 11 (141226945713246) box11663_14_gram56 box11663_14_gram127
private theorem box11663_14_gram55_checked : box11663_14_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram55_run box11663_14_gram55_left_eq box11663_14_gram55_right_eq box11663_14_gram56_checked box11663_14_gram127_checked

def box11663_14_gram29 : Tree 12 := .split 0 0x0 8 11 (-115280204358798) box11663_14_gram30 box11663_14_gram55
private theorem box11663_14_gram29_checked : box11663_14_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram29_run box11663_14_gram29_left_eq box11663_14_gram29_right_eq box11663_14_gram30_checked box11663_14_gram55_checked

def box11663_14_gram28 : Tree 12 := .split 0 0x0 3 11 (119053892000608) box11663_14_gram29 box11663_14_gram168
private theorem box11663_14_gram28_checked : box11663_14_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram28_run box11663_14_gram28_left_eq box11663_14_gram28_right_eq box11663_14_gram29_checked box11663_14_gram168_checked

def box11663_14_gram0 : Tree 12 := .split 12 0xa49595a460323260b5a9b4a984a9a495b063603240313260 0 11 (73124469683986) box11663_14_gram1 box11663_14_gram28
private theorem box11663_14_gram0_checked : box11663_14_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_start = true :=
  Tree.checkToFrom_split_eq box11663_14_gram0_run box11663_14_gram0_left_eq box11663_14_gram0_right_eq box11663_14_gram1_checked box11663_14_gram28_checked

def box11663_14 : CoherenceTree 12 := .box box11663_14_gram0

theorem box11663_14_checked : box11663_14.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11663_14_gram0)
    box11663_14_start_eq box11663_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
