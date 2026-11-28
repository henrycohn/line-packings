module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.box22839_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.box22839_8_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.box22839_8_gram74

/-! # Gram checks for row 22839 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_8_gram36 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 4 5 (161973164625161) box22839_8_gram37 box22839_8_gram74
private theorem box22839_8_gram36_checked : box22839_8_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram36_run box22839_8_gram36_left_eq box22839_8_gram36_right_eq box22839_8_gram37_checked box22839_8_gram74_checked

def box22839_8_gram0 : Tree 12 := .split 15 0x2130321098a321533210a398b3a9a0932153857153717351853164904390 4 5 (116833522949415) box22839_8_gram1 box22839_8_gram36
private theorem box22839_8_gram0_checked : box22839_8_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_start = true :=
  Tree.checkToFrom_split_eq box22839_8_gram0_run box22839_8_gram0_left_eq box22839_8_gram0_right_eq box22839_8_gram1_checked box22839_8_gram36_checked

def box22839_8 : CoherenceTree 12 := .box box22839_8_gram0

theorem box22839_8_checked : box22839_8.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22839_8_gram0)
    box22839_8_start_eq box22839_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
