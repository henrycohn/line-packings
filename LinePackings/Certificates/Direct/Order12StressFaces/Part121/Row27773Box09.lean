module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.box27773_9_gram70

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_9_gram6 : Tree 12 := .split 0 0x0 1 2 (55825171224638) box27773_9_gram7 box27773_9_gram16
private theorem box27773_9_gram6_checked : box27773_9_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram6_run box27773_9_gram6_left_eq box27773_9_gram6_right_eq box27773_9_gram7_checked box27773_9_gram16_checked

def box27773_9_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (72551732516032) box27773_9_gram3 box27773_9_gram6
private theorem box27773_9_gram2_checked : box27773_9_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram2_run box27773_9_gram2_left_eq box27773_9_gram2_right_eq box27773_9_gram3_checked box27773_9_gram6_checked

def box27773_9_gram1 : Tree 12 := .split 0 0x0 1 2 (88332935587362) box27773_9_gram2 box27773_9_gram33
private theorem box27773_9_gram1_checked : box27773_9_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram1_run box27773_9_gram1_left_eq box27773_9_gram1_right_eq box27773_9_gram2_checked box27773_9_gram33_checked

def box27773_9_gram44 : Tree 12 := .split 1 0x4051 1 2 (55825171224638) box27773_9_gram45 box27773_9_gram54
private theorem box27773_9_gram44_checked : box27773_9_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram44_run box27773_9_gram44_left_eq box27773_9_gram44_right_eq box27773_9_gram45_checked box27773_9_gram54_checked

def box27773_9_gram43 : Tree 12 := .split 2 0xa2878271 0 5 (162505405643904) box27773_9_gram44 box27773_9_gram65
private theorem box27773_9_gram43_checked : box27773_9_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram43_run box27773_9_gram43_left_eq box27773_9_gram43_right_eq box27773_9_gram44_checked box27773_9_gram65_checked

def box27773_9_gram42 : Tree 12 := .split 0 0x0 1 2 (88332935587362) box27773_9_gram43 box27773_9_gram70
private theorem box27773_9_gram42_checked : box27773_9_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram42_run box27773_9_gram42_left_eq box27773_9_gram42_right_eq box27773_9_gram43_checked box27773_9_gram70_checked

def box27773_9_gram0 : Tree 12 := .split 3 0xa6b49254a781 0 5 (117528569079968) box27773_9_gram1 box27773_9_gram42
private theorem box27773_9_gram0_checked : box27773_9_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_start = true :=
  Tree.checkToFrom_split_eq box27773_9_gram0_run box27773_9_gram0_left_eq box27773_9_gram0_right_eq box27773_9_gram1_checked box27773_9_gram42_checked

def box27773_9 : CoherenceTree 12 := .box box27773_9_gram0

theorem box27773_9_checked : box27773_9.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27773_9_gram0)
    box27773_9_start_eq box27773_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
