module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.box27773_12_gram98

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_12_gram8 : Tree 12 := .split 0 0x0 1 2 (58688933045736) box27773_12_gram9 box27773_12_gram20
private theorem box27773_12_gram8_checked : box27773_12_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram8_run box27773_12_gram8_left_eq box27773_12_gram8_right_eq box27773_12_gram9_checked box27773_12_gram20_checked

def box27773_12_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (75137100611486) box27773_12_gram3 box27773_12_gram8
private theorem box27773_12_gram2_checked : box27773_12_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram2_run box27773_12_gram2_left_eq box27773_12_gram2_right_eq box27773_12_gram3_checked box27773_12_gram8_checked

def box27773_12_gram1 : Tree 12 := .split 0 0x0 1 2 (90789704607014) box27773_12_gram2 box27773_12_gram45
private theorem box27773_12_gram1_checked : box27773_12_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram1_run box27773_12_gram1_left_eq box27773_12_gram1_right_eq box27773_12_gram2_checked box27773_12_gram45_checked

def box27773_12_gram60 : Tree 12 := .split 1 0x4051 1 2 (58688933045736) box27773_12_gram61 box27773_12_gram76
private theorem box27773_12_gram60_checked : box27773_12_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram60_run box27773_12_gram60_left_eq box27773_12_gram60_right_eq box27773_12_gram61_checked box27773_12_gram76_checked

def box27773_12_gram59 : Tree 12 := .split 2 0xa2878271 0 5 (164106066822922) box27773_12_gram60 box27773_12_gram93
private theorem box27773_12_gram59_checked : box27773_12_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram59_run box27773_12_gram59_left_eq box27773_12_gram59_right_eq box27773_12_gram60_checked box27773_12_gram93_checked

def box27773_12_gram58 : Tree 12 := .split 0 0x0 1 2 (90789704607014) box27773_12_gram59 box27773_12_gram98
private theorem box27773_12_gram58_checked : box27773_12_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram58_run box27773_12_gram58_left_eq box27773_12_gram58_right_eq box27773_12_gram59_checked box27773_12_gram98_checked

def box27773_12_gram0 : Tree 12 := .split 8 0x21303210a6b4b764b2649264a7812130 0 5 (119621583717204) box27773_12_gram1 box27773_12_gram58
private theorem box27773_12_gram0_checked : box27773_12_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_start = true :=
  Tree.checkToFrom_split_eq box27773_12_gram0_run box27773_12_gram0_left_eq box27773_12_gram0_right_eq box27773_12_gram1_checked box27773_12_gram58_checked

def box27773_12 : CoherenceTree 12 := .box box27773_12_gram0

theorem box27773_12_checked : box27773_12.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27773_12_gram0)
    box27773_12_start_eq box27773_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
