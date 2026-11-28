module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.box12898_14_gram114

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_14_gram43 : Tree 12 := .split 0 0x0 6 7 (51347244694184) box12898_14_gram44 box12898_14_gram65
private theorem box12898_14_gram43_checked : box12898_14_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram43_run box12898_14_gram43_left_eq box12898_14_gram43_right_eq box12898_14_gram44_checked box12898_14_gram65_checked

def box12898_14_gram42 : Tree 12 := .split 0 0x0 7 8 (159515914551832) box12898_14_gram43 box12898_14_gram96
private theorem box12898_14_gram42_checked : box12898_14_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram42_run box12898_14_gram42_left_eq box12898_14_gram42_right_eq box12898_14_gram43_checked box12898_14_gram96_checked

def box12898_14_gram41 : Tree 12 := .split 0 0x0 6 7 (73916127129659) box12898_14_gram42 box12898_14_gram103
private theorem box12898_14_gram41_checked : box12898_14_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram41_run box12898_14_gram41_left_eq box12898_14_gram41_right_eq box12898_14_gram42_checked box12898_14_gram103_checked

def box12898_14_gram1 : Tree 12 := .split 0 0x0 7 8 (117249782644779) box12898_14_gram2 box12898_14_gram41
private theorem box12898_14_gram1_checked : box12898_14_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram1_run box12898_14_gram1_left_eq box12898_14_gram1_right_eq box12898_14_gram2_checked box12898_14_gram41_checked

def box12898_14_gram0 : Tree 12 := .split 8 0x3260213060323260a9426032b295a263 6 7 (119053892000608) box12898_14_gram1 box12898_14_gram114
private theorem box12898_14_gram0_checked : box12898_14_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_start = true :=
  Tree.checkToFrom_split_eq box12898_14_gram0_run box12898_14_gram0_left_eq box12898_14_gram0_right_eq box12898_14_gram1_checked box12898_14_gram114_checked

def box12898_14 : CoherenceTree 12 := .box box12898_14_gram0

theorem box12898_14_checked : box12898_14.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12898_14_gram0)
    box12898_14_start_eq box12898_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
