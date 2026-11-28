module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.box21991_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.box21991_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.box21991_14_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.box21991_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.box21991_14_gram44

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21991_14_gram26 : Tree 12 := .split 0 0x0 0 8 (178322656229859) box21991_14_gram27 box21991_14_gram44
private theorem box21991_14_gram26_checked : box21991_14_gram26.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram26_run box21991_14_gram26_left_eq box21991_14_gram26_right_eq box21991_14_gram27_checked box21991_14_gram44_checked

def box21991_14_gram20 : Tree 12 := .split 0 0x0 0 7 (173449165469531) box21991_14_gram21 box21991_14_gram26
private theorem box21991_14_gram20_checked : box21991_14_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram20_run box21991_14_gram20_left_eq box21991_14_gram20_right_eq box21991_14_gram21_checked box21991_14_gram26_checked

def box21991_14_gram4 : Tree 12 := .split 3 0x21303210a253 0 8 (146946454810280) box21991_14_gram5 box21991_14_gram20
private theorem box21991_14_gram4_checked : box21991_14_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram4_run box21991_14_gram4_left_eq box21991_14_gram4_right_eq box21991_14_gram5_checked box21991_14_gram20_checked

def box21991_14_gram0 : Tree 12 := .split 14 0x7185805150212130321097bab3a9a5b785b7a5877385218521303210 0 7 (137199473289623) box21991_14_gram1 box21991_14_gram4
private theorem box21991_14_gram0_checked : box21991_14_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_start = true :=
  Tree.checkToFrom_split_eq box21991_14_gram0_run box21991_14_gram0_left_eq box21991_14_gram0_right_eq box21991_14_gram1_checked box21991_14_gram4_checked

def box21991_14 : CoherenceTree 12 := .box box21991_14_gram0

theorem box21991_14_checked : box21991_14.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21991_14_gram0)
    box21991_14_start_eq box21991_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
