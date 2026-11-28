module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.box27970_11_gram110

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_11_gram12 : Tree 12 := .split 0 0x0 1 11 (53210751201798) box27970_11_gram13 box27970_11_gram30
private theorem box27970_11_gram12_checked : box27970_11_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram12_run box27970_11_gram12_left_eq box27970_11_gram12_right_eq box27970_11_gram13_checked box27970_11_gram30_checked

def box27970_11_gram2 : Tree 12 := .split 0 0x0 3 11 (-162539828117555) box27970_11_gram3 box27970_11_gram12
private theorem box27970_11_gram2_checked : box27970_11_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram2_run box27970_11_gram2_left_eq box27970_11_gram2_right_eq box27970_11_gram3_checked box27970_11_gram12_checked

def box27970_11_gram1 : Tree 12 := .split 0 0x0 1 11 (80925531998499) box27970_11_gram2 box27970_11_gram49
private theorem box27970_11_gram1_checked : box27970_11_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram1_run box27970_11_gram1_left_eq box27970_11_gram1_right_eq box27970_11_gram2_checked box27970_11_gram49_checked

def box27970_11_gram80 : Tree 12 := .split 1 0xb451 3 11 (-94017899261327) box27970_11_gram81 box27970_11_gram96
private theorem box27970_11_gram80_checked : box27970_11_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram80_run box27970_11_gram80_left_eq box27970_11_gram80_right_eq box27970_11_gram81_checked box27970_11_gram96_checked

def box27970_11_gram54 : Tree 12 := .split 0 0x0 1 11 (69560036748830) box27970_11_gram55 box27970_11_gram80
private theorem box27970_11_gram54_checked : box27970_11_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram54_run box27970_11_gram54_left_eq box27970_11_gram54_right_eq box27970_11_gram55_checked box27970_11_gram80_checked

def box27970_11_gram53 : Tree 12 := .split 0 0x0 3 11 (-71177256309251) box27970_11_gram54 box27970_11_gram109
private theorem box27970_11_gram53_checked : box27970_11_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram53_run box27970_11_gram53_left_eq box27970_11_gram53_right_eq box27970_11_gram54_checked box27970_11_gram109_checked

def box27970_11_gram52 : Tree 12 := .split 1 0xb093 1 11 (113624103092562) box27970_11_gram53 box27970_11_gram110
private theorem box27970_11_gram52_checked : box27970_11_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram52_run box27970_11_gram52_left_eq box27970_11_gram52_right_eq box27970_11_gram53_checked box27970_11_gram110_checked

def box27970_11_gram0 : Tree 12 := .split 10 0x32102130321021303210213032102130a093a395 3 11 (-116858542213403) box27970_11_gram1 box27970_11_gram52
private theorem box27970_11_gram0_checked : box27970_11_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_start = true :=
  Tree.checkToFrom_split_eq box27970_11_gram0_run box27970_11_gram0_left_eq box27970_11_gram0_right_eq box27970_11_gram1_checked box27970_11_gram52_checked

def box27970_11 : CoherenceTree 12 := .box box27970_11_gram0

theorem box27970_11_checked : box27970_11.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27970_11_gram0)
    box27970_11_start_eq box27970_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
