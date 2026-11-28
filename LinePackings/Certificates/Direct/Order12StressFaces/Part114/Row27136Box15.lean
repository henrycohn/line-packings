module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.box27136_15_gram138

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_15_gram86 : Tree 12 := .split 0 0x0 4 7 (-42995748402275) box27136_15_gram87 box27136_15_gram102
private theorem box27136_15_gram86_checked : box27136_15_gram86.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram86_run box27136_15_gram86_left_eq box27136_15_gram86_right_eq box27136_15_gram87_checked box27136_15_gram102_checked

def box27136_15_gram109 : Tree 12 := .split 2 0x60727043 4 7 (-42995748402275) box27136_15_gram110 box27136_15_gram121
private theorem box27136_15_gram109_checked : box27136_15_gram109.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram109_run box27136_15_gram109_left_eq box27136_15_gram109_right_eq box27136_15_gram110_checked box27136_15_gram121_checked

def box27136_15_gram85 : Tree 12 := .split 2 0x90439374 3 7 (143719492372233) box27136_15_gram86 box27136_15_gram109
private theorem box27136_15_gram85_checked : box27136_15_gram85.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram85_run box27136_15_gram85_left_eq box27136_15_gram85_right_eq box27136_15_gram86_checked box27136_15_gram109_checked

def box27136_15_gram49 : Tree 12 := .split 0 0x0 4 7 (-56115124850947) box27136_15_gram50 box27136_15_gram85
private theorem box27136_15_gram49_checked : box27136_15_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram49_run box27136_15_gram49_left_eq box27136_15_gram49_right_eq box27136_15_gram50_checked box27136_15_gram85_checked

def box27136_15_gram48 : Tree 12 := .split 0 0x0 3 7 (165712614131302) box27136_15_gram49 box27136_15_gram138
private theorem box27136_15_gram48_checked : box27136_15_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram48_run box27136_15_gram48_left_eq box27136_15_gram48_right_eq box27136_15_gram49_checked box27136_15_gram138_checked

def box27136_15_gram46 : Tree 12 := .split 0 0x0 4 7 (-82353877748291) box27136_15_gram47 box27136_15_gram48
private theorem box27136_15_gram46_checked : box27136_15_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram46_run box27136_15_gram46_left_eq box27136_15_gram46_right_eq box27136_15_gram47_checked box27136_15_gram48_checked

def box27136_15_gram0 : Tree 12 := .split 9 0x2130321092762130719454a3a04376929041 3 7 (121726370613165) box27136_15_gram1 box27136_15_gram46
private theorem box27136_15_gram0_checked : box27136_15_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_start = true :=
  Tree.checkToFrom_split_eq box27136_15_gram0_run box27136_15_gram0_left_eq box27136_15_gram0_right_eq box27136_15_gram1_checked box27136_15_gram46_checked

def box27136_15 : CoherenceTree 12 := .box box27136_15_gram0

theorem box27136_15_checked : box27136_15.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27136_15_gram0)
    box27136_15_start_eq box27136_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
