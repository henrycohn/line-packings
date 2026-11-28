module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.box5674_14_gram154

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_14_gram5 : Tree 12 := .split 1 0x7263 1 9 (69023356678470) box5674_14_gram6 box5674_14_gram25
private theorem box5674_14_gram5_checked : box5674_14_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram5_run box5674_14_gram5_left_eq box5674_14_gram5_right_eq box5674_14_gram6_checked box5674_14_gram25_checked

def box5674_14_gram3 : Tree 12 := .split 4 0x40319063b9324391 7 9 (-164191656871557) box5674_14_gram4 box5674_14_gram5
private theorem box5674_14_gram3_checked : box5674_14_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram3_run box5674_14_gram3_left_eq box5674_14_gram3_right_eq box5674_14_gram4_checked box5674_14_gram5_checked

def box5674_14_gram2 : Tree 12 := .split 0 0x0 3 9 (-130142955672645) box5674_14_gram3 box5674_14_gram36
private theorem box5674_14_gram2_checked : box5674_14_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram2_run box5674_14_gram2_left_eq box5674_14_gram2_right_eq box5674_14_gram3_checked box5674_14_gram36_checked

def box5674_14_gram1 : Tree 12 := .split 21 0xb26332109162213032106032326121303210326121303210326121303210326121303210326121303210 1 9 (109268351098231) box5674_14_gram2 box5674_14_gram47
private theorem box5674_14_gram1_checked : box5674_14_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram1_run box5674_14_gram1_left_eq box5674_14_gram1_right_eq box5674_14_gram2_checked box5674_14_gram47_checked

def box5674_14_gram54 : Tree 12 := .split 3 0x804140314391 7 9 (-96485009565134) box5674_14_gram55 box5674_14_gram68
private theorem box5674_14_gram54_checked : box5674_14_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram54_run box5674_14_gram54_left_eq box5674_14_gram54_right_eq box5674_14_gram55_checked box5674_14_gram68_checked

def box5674_14_gram53 : Tree 12 := .split 0 0x0 1 9 (61324835932848) box5674_14_gram54 box5674_14_gram79
private theorem box5674_14_gram53_checked : box5674_14_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram53_run box5674_14_gram53_left_eq box5674_14_gram53_right_eq box5674_14_gram54_checked box5674_14_gram79_checked

def box5674_14_gram51 : Tree 12 := .split 0 0x0 3 9 (-169736188707576) box5674_14_gram52 box5674_14_gram53
private theorem box5674_14_gram51_checked : box5674_14_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram51_run box5674_14_gram51_left_eq box5674_14_gram51_right_eq box5674_14_gram52_checked box5674_14_gram53_checked

def box5674_14_gram50 : Tree 12 := .split 0 0x0 7 9 (-73916127129659) box5674_14_gram51 box5674_14_gram92
private theorem box5674_14_gram50_checked : box5674_14_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram50_run box5674_14_gram50_left_eq box5674_14_gram50_right_eq box5674_14_gram51_checked box5674_14_gram92_checked

def box5674_14_gram49 : Tree 12 := .split 0 0x0 3 9 (-130142955672645) box5674_14_gram50 box5674_14_gram107
private theorem box5674_14_gram49_checked : box5674_14_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram49_run box5674_14_gram49_left_eq box5674_14_gram49_right_eq box5674_14_gram50_checked box5674_14_gram107_checked

def box5674_14_gram48 : Tree 12 := .split 16 0x9162213032103261723021303210326121303210603232612130326121303210 1 9 (109268351098231) box5674_14_gram49 box5674_14_gram154
private theorem box5674_14_gram48_checked : box5674_14_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram48_run box5674_14_gram48_left_eq box5674_14_gram48_right_eq box5674_14_gram49_checked box5674_14_gram154_checked

def box5674_14_gram0 : Tree 12 := .split 11 0x2130326121303210326121303210b163659232612130 7 9 (-119053892000608) box5674_14_gram1 box5674_14_gram48
private theorem box5674_14_gram0_checked : box5674_14_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_start = true :=
  Tree.checkToFrom_split_eq box5674_14_gram0_run box5674_14_gram0_left_eq box5674_14_gram0_right_eq box5674_14_gram1_checked box5674_14_gram48_checked

def box5674_14 : CoherenceTree 12 := .box box5674_14_gram0

theorem box5674_14_checked : box5674_14.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5674_14_gram0)
    box5674_14_start_eq box5674_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
