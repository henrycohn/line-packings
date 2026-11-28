module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.box8291_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.box8291_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.box8291_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.box8291_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.box8291_15_gram48

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8291_15_gram22 : Tree 12 := .split 0 0x0 0 4 (54216302351430) box8291_15_gram23 box8291_15_gram36
private theorem box8291_15_gram22_checked : box8291_15_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram22_run box8291_15_gram22_left_eq box8291_15_gram22_right_eq box8291_15_gram23_checked box8291_15_gram36_checked

def box8291_15_gram21 : Tree 12 := .split 0 0x0 0 6 (158078026403057) box8291_15_gram22 box8291_15_gram47
private theorem box8291_15_gram21_checked : box8291_15_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram21_run box8291_15_gram21_left_eq box8291_15_gram21_right_eq box8291_15_gram22_checked box8291_15_gram47_checked

def box8291_15_gram20 : Tree 12 := .split 3 0x908480a64061 0 4 (78556232749259) box8291_15_gram21 box8291_15_gram48
private theorem box8291_15_gram20_checked : box8291_15_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram20_run box8291_15_gram20_left_eq box8291_15_gram20_right_eq box8291_15_gram21_checked box8291_15_gram48_checked

def box8291_15_gram0 : Tree 12 := .split 14 0x321087a9b4a8b69892a682a6a28651a4b374a864b25460428341a041 0 6 (115344141586572) box8291_15_gram1 box8291_15_gram20
private theorem box8291_15_gram0_checked : box8291_15_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_start = true :=
  Tree.checkToFrom_split_eq box8291_15_gram0_run box8291_15_gram0_left_eq box8291_15_gram0_right_eq box8291_15_gram1_checked box8291_15_gram20_checked

def box8291_15 : CoherenceTree 12 := .box box8291_15_gram0

theorem box8291_15_checked : box8291_15.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box8291_15_gram0)
    box8291_15_start_eq box8291_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
