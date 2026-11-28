module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.box27919_12_gram158

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_12_gram20 : Tree 12 := .split 1 0x9783 1 7 (-92997719735622) box27919_12_gram21 box27919_12_gram28
private theorem box27919_12_gram20_checked : box27919_12_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram20_run box27919_12_gram20_left_eq box27919_12_gram20_right_eq box27919_12_gram21_checked box27919_12_gram28_checked

def box27919_12_gram54 : Tree 12 := .split 11 0x502143502130321050212130978385b2547182713271 3 7 (60496355775185) box27919_12_gram55 box27919_12_gram64
private theorem box27919_12_gram54_checked : box27919_12_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram54_run box27919_12_gram54_left_eq box27919_12_gram54_right_eq box27919_12_gram55_checked box27919_12_gram64_checked

def box27919_12_gram77 : Tree 12 := .split 4 0x9783854143755471 3 7 (60496355775185) box27919_12_gram78 box27919_12_gram93
private theorem box27919_12_gram77_checked : box27919_12_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram77_run box27919_12_gram77_left_eq box27919_12_gram77_right_eq box27919_12_gram78_checked box27919_12_gram93_checked

def box27919_12_gram53 : Tree 12 := .split 0 0x0 1 7 (-92997719735622) box27919_12_gram54 box27919_12_gram77
private theorem box27919_12_gram53_checked : box27919_12_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram53_run box27919_12_gram53_left_eq box27919_12_gram53_right_eq box27919_12_gram54_checked box27919_12_gram77_checked

def box27919_12_gram19 : Tree 12 := .split 0 0x0 3 7 (49193624344943) box27919_12_gram20 box27919_12_gram53
private theorem box27919_12_gram19_checked : box27919_12_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram19_run box27919_12_gram19_left_eq box27919_12_gram19_right_eq box27919_12_gram20_checked box27919_12_gram53_checked

def box27919_12_gram18 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27919_12_gram19 box27919_12_gram108
private theorem box27919_12_gram18_checked : box27919_12_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram18_run box27919_12_gram18_left_eq box27919_12_gram18_right_eq box27919_12_gram19_checked box27919_12_gram108_checked

def box27919_12_gram123 : Tree 12 := .split 2 0x85415471 3 7 (83101818635670) box27919_12_gram124 box27919_12_gram139
private theorem box27919_12_gram123_checked : box27919_12_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram123_run box27919_12_gram123_left_eq box27919_12_gram123_right_eq box27919_12_gram124_checked box27919_12_gram139_checked

def box27919_12_gram111 : Tree 12 := .split 0 0x0 1 7 (-92997719735622) box27919_12_gram112 box27919_12_gram123
private theorem box27919_12_gram111_checked : box27919_12_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram111_run box27919_12_gram111_left_eq box27919_12_gram111_right_eq box27919_12_gram112_checked box27919_12_gram123_checked

def box27919_12_gram110 : Tree 12 := .split 2 0x82713271 3 7 (94404550065913) box27919_12_gram111 box27919_12_gram150
private theorem box27919_12_gram110_checked : box27919_12_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram110_run box27919_12_gram110_left_eq box27919_12_gram110_right_eq box27919_12_gram111_checked box27919_12_gram150_checked

def box27919_12_gram109 : Tree 12 := .split 0 0x0 1 7 (-70861200318567) box27919_12_gram110 box27919_12_gram157
private theorem box27919_12_gram109_checked : box27919_12_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram109_run box27919_12_gram109_left_eq box27919_12_gram109_right_eq box27919_12_gram110_checked box27919_12_gram157_checked

def box27919_12_gram17 : Tree 12 := .split 0 0x0 3 7 (71799087205428) box27919_12_gram18 box27919_12_gram109
private theorem box27919_12_gram17_checked : box27919_12_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram17_run box27919_12_gram17_left_eq box27919_12_gram17_right_eq box27919_12_gram18_checked box27919_12_gram109_checked

def box27919_12_gram1 : Tree 12 := .split 0 0x0 1 7 (-115134239152676) box27919_12_gram2 box27919_12_gram17
private theorem box27919_12_gram1_checked : box27919_12_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram1_run box27919_12_gram1_left_eq box27919_12_gram1_right_eq box27919_12_gram2_checked box27919_12_gram17_checked

def box27919_12_gram0 : Tree 12 := .split 2 0x92b5b152 3 7 (117010012926399) box27919_12_gram1 box27919_12_gram158
private theorem box27919_12_gram0_checked : box27919_12_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_start = true :=
  Tree.checkToFrom_split_eq box27919_12_gram0_run box27919_12_gram0_left_eq box27919_12_gram0_right_eq box27919_12_gram1_checked box27919_12_gram158_checked

def box27919_12 : CoherenceTree 12 := .box box27919_12_gram0

theorem box27919_12_checked : box27919_12.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27919_12_gram0)
    box27919_12_start_eq box27919_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
