module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.box27696_13_gram82

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_13_gram15 : Tree 12 := .split 3 0xa395a3b8b376 7 11 (-88960452226129) box27696_13_gram16 box27696_13_gram27
private theorem box27696_13_gram15_checked : box27696_13_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram15_run box27696_13_gram15_left_eq box27696_13_gram15_right_eq box27696_13_gram16_checked box27696_13_gram27_checked

def box27696_13_gram35 : Tree 12 := .split 0 0x0 6 7 (79062393365610) box27696_13_gram36 box27696_13_gram49
private theorem box27696_13_gram35_checked : box27696_13_gram35.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram35_run box27696_13_gram35_left_eq box27696_13_gram35_right_eq box27696_13_gram36_checked box27696_13_gram49_checked

def box27696_13_gram58 : Tree 12 := .split 1 0xa8b7 6 7 (79062393365610) box27696_13_gram59 box27696_13_gram70
private theorem box27696_13_gram58_checked : box27696_13_gram58.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram58_run box27696_13_gram58_left_eq box27696_13_gram58_right_eq box27696_13_gram59_checked box27696_13_gram70_checked

def box27696_13_gram34 : Tree 12 := .split 0 0x0 7 11 (-88960452226129) box27696_13_gram35 box27696_13_gram58
private theorem box27696_13_gram34_checked : box27696_13_gram34.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram34_run box27696_13_gram34_left_eq box27696_13_gram34_right_eq box27696_13_gram35_checked box27696_13_gram58_checked

def box27696_13_gram14 : Tree 12 := .split 2 0xa8b7b397 6 7 (62301049663310) box27696_13_gram15 box27696_13_gram34
private theorem box27696_13_gram14_checked : box27696_13_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram14_run box27696_13_gram14_left_eq box27696_13_gram14_right_eq box27696_13_gram15_checked box27696_13_gram34_checked

def box27696_13_gram13 : Tree 12 := .split 1 0x7386 7 11 (-68899755570323) box27696_13_gram14 box27696_13_gram81
private theorem box27696_13_gram13_checked : box27696_13_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram13_run box27696_13_gram13_left_eq box27696_13_gram13_right_eq box27696_13_gram14_checked box27696_13_gram81_checked

def box27696_13_gram12 : Tree 12 := .split 0 0x0 6 7 (95823737067911) box27696_13_gram13 box27696_13_gram82
private theorem box27696_13_gram12_checked : box27696_13_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram12_run box27696_13_gram12_left_eq box27696_13_gram12_right_eq box27696_13_gram13_checked box27696_13_gram82_checked

def box27696_13_gram0 : Tree 12 := .split 7 0xa6957395b1846184856364818531 7 11 (-109021148881935) box27696_13_gram1 box27696_13_gram12
private theorem box27696_13_gram0_checked : box27696_13_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_start = true :=
  Tree.checkToFrom_split_eq box27696_13_gram0_run box27696_13_gram0_left_eq box27696_13_gram0_right_eq box27696_13_gram1_checked box27696_13_gram12_checked

def box27696_13 : CoherenceTree 12 := .box box27696_13_gram0

theorem box27696_13_checked : box27696_13.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27696_13_gram0)
    box27696_13_start_eq box27696_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
