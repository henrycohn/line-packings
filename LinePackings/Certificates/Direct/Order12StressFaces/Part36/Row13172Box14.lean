module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.box13172_14_gram92

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_14_gram32 : Tree 12 := .split 27 0xb043b3a8a8b3b3a7b740b043b3a8a8b3b3a7b740a873b0438740b3a8a8b3b3a8b3a7a8738473b74087408470a0737043b04190414031 3 10 (-117924729310896) box13172_14_gram33 box13172_14_gram40
private theorem box13172_14_gram32_checked : box13172_14_gram32.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram32_run box13172_14_gram32_left_eq box13172_14_gram32_right_eq box13172_14_gram33_checked box13172_14_gram40_checked

def box13172_14_gram31 : Tree 12 := .split 0 0x0 3 4 (88755619563908) box13172_14_gram32 box13172_14_gram49
private theorem box13172_14_gram31_checked : box13172_14_gram31.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram31_run box13172_14_gram31_left_eq box13172_14_gram31_right_eq box13172_14_gram32_checked box13172_14_gram49_checked

def box13172_14_gram64 : Tree 12 := .split 2 0x70434031 3 10 (-97612575437205) box13172_14_gram65 box13172_14_gram76
private theorem box13172_14_gram64_checked : box13172_14_gram64.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram64_run box13172_14_gram64_left_eq box13172_14_gram64_right_eq box13172_14_gram65_checked box13172_14_gram76_checked

def box13172_14_gram58 : Tree 12 := .split 0 0x0 3 4 (88755619563908) box13172_14_gram59 box13172_14_gram64
private theorem box13172_14_gram58_checked : box13172_14_gram58.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram58_run box13172_14_gram58_left_eq box13172_14_gram58_right_eq box13172_14_gram59_checked box13172_14_gram64_checked

def box13172_14_gram30 : Tree 12 := .split 2 0xa0414031 3 10 (-107768652374050) box13172_14_gram31 box13172_14_gram58
private theorem box13172_14_gram30_checked : box13172_14_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram30_run box13172_14_gram30_left_eq box13172_14_gram30_right_eq box13172_14_gram31_checked box13172_14_gram58_checked

def box13172_14_gram18 : Tree 12 := .split 1 0x63a7 3 4 (68763200462175) box13172_14_gram19 box13172_14_gram30
private theorem box13172_14_gram18_checked : box13172_14_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram18_run box13172_14_gram18_left_eq box13172_14_gram18_right_eq box13172_14_gram19_checked box13172_14_gram30_checked

def box13172_14_gram17 : Tree 12 := .split 1 0x4031 3 10 (-87456498500359) box13172_14_gram18 box13172_14_gram83
private theorem box13172_14_gram17_checked : box13172_14_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram17_run box13172_14_gram17_left_eq box13172_14_gram17_right_eq box13172_14_gram18_checked box13172_14_gram83_checked

def box13172_14_gram16 : Tree 12 := .split 0 0x0 3 4 (108748038665641) box13172_14_gram17 box13172_14_gram92
private theorem box13172_14_gram16_checked : box13172_14_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram16_run box13172_14_gram16_left_eq box13172_14_gram16_right_eq box13172_14_gram17_checked box13172_14_gram92_checked

def box13172_14_gram0 : Tree 12 := .split 7 0x84b942a7a9b6a276b085b7a2a372 3 10 (-128080806247741) box13172_14_gram1 box13172_14_gram16
private theorem box13172_14_gram0_checked : box13172_14_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_start = true :=
  Tree.checkToFrom_split_eq box13172_14_gram0_run box13172_14_gram0_left_eq box13172_14_gram0_right_eq box13172_14_gram1_checked box13172_14_gram16_checked

def box13172_14 : CoherenceTree 12 := .box box13172_14_gram0

theorem box13172_14_checked : box13172_14.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13172_14_gram0)
    box13172_14_start_eq box13172_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
