module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.box27785_9_gram54

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_9_gram22 : Tree 12 := .split 3 0xb193b3849143 4 8 (-86964434156857) box27785_9_gram23 box27785_9_gram36
private theorem box27785_9_gram22_checked : box27785_9_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram22_run box27785_9_gram22_left_eq box27785_9_gram22_right_eq box27785_9_gram23_checked box27785_9_gram36_checked

def box27785_9_gram12 : Tree 12 := .split 0 0x0 3 4 (86532592208136) box27785_9_gram13 box27785_9_gram22
private theorem box27785_9_gram12_checked : box27785_9_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram12_run box27785_9_gram12_left_eq box27785_9_gram12_right_eq box27785_9_gram13_checked box27785_9_gram22_checked

def box27785_9_gram11 : Tree 12 := .split 0 0x0 4 8 (-65748758391876) box27785_9_gram12 box27785_9_gram53
private theorem box27785_9_gram11_checked : box27785_9_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram11_run box27785_9_gram11_left_eq box27785_9_gram11_right_eq box27785_9_gram12_checked box27785_9_gram53_checked

def box27785_9_gram10 : Tree 12 := .split 0 0x0 3 4 (125527375996922) box27785_9_gram11 box27785_9_gram54
private theorem box27785_9_gram10_checked : box27785_9_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram10_run box27785_9_gram10_left_eq box27785_9_gram10_right_eq box27785_9_gram11_checked box27785_9_gram54_checked

def box27785_9_gram0 : Tree 12 := .split 11 0xb27676b28430321042b7b27676b28271439021303210 4 8 (-108180109921838) box27785_9_gram1 box27785_9_gram10
private theorem box27785_9_gram0_checked : box27785_9_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_start = true :=
  Tree.checkToFrom_split_eq box27785_9_gram0_run box27785_9_gram0_left_eq box27785_9_gram0_right_eq box27785_9_gram1_checked box27785_9_gram10_checked

def box27785_9 : CoherenceTree 12 := .box box27785_9_gram0

theorem box27785_9_checked : box27785_9.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27785_9_gram0)
    box27785_9_start_eq box27785_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
