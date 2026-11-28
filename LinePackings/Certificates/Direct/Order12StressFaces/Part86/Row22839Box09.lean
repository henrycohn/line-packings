module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.box22839_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.box22839_9_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.box22839_9_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09.box22839_9_gram78

/-! # Gram checks for row 22839 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_9_gram41 : Tree 12 := .split 1 0x9541 0 5 (166794288464647) box22839_9_gram42 box22839_9_gram43
private theorem box22839_9_gram41_checked : box22839_9_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box22839_9_gram41_run box22839_9_gram41_left_eq box22839_9_gram41_right_eq box22839_9_gram42_checked box22839_9_gram43_checked

def box22839_9_gram40 : Tree 12 := .split 16 0x2130321021533210213032102153753221303210215321303210215321303210 4 5 (161714204899518) box22839_9_gram41 box22839_9_gram78
private theorem box22839_9_gram40_checked : box22839_9_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_9_gram40_run box22839_9_gram40_left_eq box22839_9_gram40_right_eq box22839_9_gram41_checked box22839_9_gram78_checked

def box22839_9_gram0 : Tree 12 := .split 15 0x5031502121303210b3a92153857154715371735132518531649021303210 4 5 (117001101917044) box22839_9_gram1 box22839_9_gram40
private theorem box22839_9_gram0_checked : box22839_9_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_9_start = true :=
  Tree.checkToFrom_split_eq box22839_9_gram0_run box22839_9_gram0_left_eq box22839_9_gram0_right_eq box22839_9_gram1_checked box22839_9_gram40_checked

def box22839_9 : CoherenceTree 12 := .box box22839_9_gram0

theorem box22839_9_checked : box22839_9.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22839_9_gram0)
    box22839_9_start_eq box22839_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
