module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box09.box6980_9_gram58

/-! # Gram checks for row 6980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_9_gram13 : Tree 12 := .split 11 0x2170b286725182702170867370635072765172515163 3 4 (68453218315523) box6980_9_gram14 box6980_9_gram41
private theorem box6980_9_gram13_checked : box6980_9_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram13_run box6980_9_gram13_left_eq box6980_9_gram13_right_eq box6980_9_gram14_checked box6980_9_gram41_checked

def box6980_9_gram12 : Tree 12 := .split 0 0x0 3 5 (-77854110044614) box6980_9_gram13 box6980_9_gram44
private theorem box6980_9_gram12_checked : box6980_9_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram12_run box6980_9_gram12_left_eq box6980_9_gram12_right_eq box6980_9_gram13_checked box6980_9_gram44_checked

def box6980_9_gram11 : Tree 12 := .split 0 0x0 1 5 (25868531381382) box6980_9_gram12 box6980_9_gram57
private theorem box6980_9_gram11_checked : box6980_9_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box6980_9_gram11_run box6980_9_gram11_left_eq box6980_9_gram11_right_eq box6980_9_gram12_checked box6980_9_gram57_checked

def box6980_9_gram10 : Tree 12 := .split 19 0x2130321021303210726132617621213032103261213032103261213032105471326121303210 3 4 (113589029769133) box6980_9_gram11 box6980_9_gram58
private theorem box6980_9_gram10_checked : box6980_9_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_9_gram10_run box6980_9_gram10_left_eq box6980_9_gram10_right_eq box6980_9_gram11_checked box6980_9_gram58_checked

def box6980_9_gram0 : Tree 12 := .split 3 0x958632612130 1 5 (-35981703775347) box6980_9_gram1 box6980_9_gram10
private theorem box6980_9_gram0_checked : box6980_9_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_9_start = true :=
  Tree.checkToFrom_split_eq box6980_9_gram0_run box6980_9_gram0_left_eq box6980_9_gram0_right_eq box6980_9_gram1_checked box6980_9_gram10_checked

def box6980_9 : CoherenceTree 12 := .box box6980_9_gram0

theorem box6980_9_checked : box6980_9.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box6980_9_gram0)
    box6980_9_start_eq box6980_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
