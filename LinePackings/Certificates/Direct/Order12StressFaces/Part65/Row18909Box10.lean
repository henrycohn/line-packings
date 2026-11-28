module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram252
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram269
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram318
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram325
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.box18909_10_gram336

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_10_gram23 : Tree 12 := .split 7 0x2153539143519375619454915391 3 9 (-66705606569323) box18909_10_gram24 box18909_10_gram29
private theorem box18909_10_gram23_checked : box18909_10_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram23_run box18909_10_gram23_left_eq box18909_10_gram23_right_eq box18909_10_gram24_checked box18909_10_gram29_checked

def box18909_10_gram22 : Tree 12 := .split 2 0x90629253 1 9 (64510838445930) box18909_10_gram23 box18909_10_gram50
private theorem box18909_10_gram22_checked : box18909_10_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram22_run box18909_10_gram22_left_eq box18909_10_gram22_right_eq box18909_10_gram23_checked box18909_10_gram50_checked

def box18909_10_gram53 : Tree 12 := .split 1 0x6397 5 9 (30519792312927) box18909_10_gram54 box18909_10_gram71
private theorem box18909_10_gram53_checked : box18909_10_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram53_run box18909_10_gram53_left_eq box18909_10_gram53_right_eq box18909_10_gram54_checked box18909_10_gram71_checked

def box18909_10_gram52 : Tree 12 := .split 1 0x9051 3 9 (-62522806515970) box18909_10_gram53 box18909_10_gram94
private theorem box18909_10_gram52_checked : box18909_10_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram52_run box18909_10_gram52_left_eq box18909_10_gram52_right_eq box18909_10_gram53_checked box18909_10_gram94_checked

def box18909_10_gram51 : Tree 12 := .split 0 0x0 1 9 (83985919876865) box18909_10_gram52 box18909_10_gram129
private theorem box18909_10_gram51_checked : box18909_10_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram51_run box18909_10_gram51_left_eq box18909_10_gram51_right_eq box18909_10_gram52_checked box18909_10_gram129_checked

def box18909_10_gram21 : Tree 12 := .split 0 0x0 5 9 (-3967361084933) box18909_10_gram22 box18909_10_gram51
private theorem box18909_10_gram21_checked : box18909_10_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram21_run box18909_10_gram21_left_eq box18909_10_gram21_right_eq box18909_10_gram22_checked box18909_10_gram51_checked

def box18909_10_gram1 : Tree 12 := .split 20 0x60525021823021303210215321303210215321303210215321303210215321303210215321303210 3 9 (-100639894167689) box18909_10_gram2 box18909_10_gram21
private theorem box18909_10_gram1_checked : box18909_10_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram1_run box18909_10_gram1_left_eq box18909_10_gram1_right_eq box18909_10_gram2_checked box18909_10_gram21_checked

def box18909_10_gram175 : Tree 12 := .split 1 0x6397 5 9 (98237588357326) box18909_10_gram176 box18909_10_gram199
private theorem box18909_10_gram175_checked : box18909_10_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram174_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram175_run box18909_10_gram175_left_eq box18909_10_gram175_right_eq box18909_10_gram176_checked box18909_10_gram199_checked

def box18909_10_gram174 : Tree 12 := .split 0 0x0 3 9 (-70267208676881) box18909_10_gram175 box18909_10_gram216
private theorem box18909_10_gram174_checked : box18909_10_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram173_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram174_run box18909_10_gram174_left_eq box18909_10_gram174_right_eq box18909_10_gram175_checked box18909_10_gram216_checked

def box18909_10_gram251 : Tree 12 := .split 0 0x0 5 9 (98237588357326) box18909_10_gram252 box18909_10_gram269
private theorem box18909_10_gram251_checked : box18909_10_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram231_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram251_run box18909_10_gram251_left_eq box18909_10_gram251_right_eq box18909_10_gram252_checked box18909_10_gram269_checked

def box18909_10_gram231 : Tree 12 := .split 4 0x917474919174a971 3 9 (-70267208676881) box18909_10_gram232 box18909_10_gram251
private theorem box18909_10_gram231_checked : box18909_10_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram173_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram231_run box18909_10_gram231_left_eq box18909_10_gram231_right_eq box18909_10_gram232_checked box18909_10_gram251_checked

def box18909_10_gram173 : Tree 12 := .split 0 0x0 1 9 (83985919876865) box18909_10_gram174 box18909_10_gram231
private theorem box18909_10_gram173_checked : box18909_10_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram172_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram173_run box18909_10_gram173_left_eq box18909_10_gram173_right_eq box18909_10_gram174_checked box18909_10_gram231_checked

def box18909_10_gram317 : Tree 12 := .split 1 0x9051 1 9 (111310876229380) box18909_10_gram318 box18909_10_gram325
private theorem box18909_10_gram317_checked : box18909_10_gram317.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram316_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram317_run box18909_10_gram317_left_eq box18909_10_gram317_right_eq box18909_10_gram318_checked box18909_10_gram325_checked

def box18909_10_gram316 : Tree 12 := .split 1 0x9532 5 9 (161963907643592) box18909_10_gram317 box18909_10_gram336
private theorem box18909_10_gram316_checked : box18909_10_gram316.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram302_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram316_run box18909_10_gram316_left_eq box18909_10_gram316_right_eq box18909_10_gram317_checked box18909_10_gram336_checked

def box18909_10_gram302 : Tree 12 := .split 5 0x91747491917474919174 3 9 (-70267208676881) box18909_10_gram303 box18909_10_gram316
private theorem box18909_10_gram302_checked : box18909_10_gram302.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram292_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram302_run box18909_10_gram302_left_eq box18909_10_gram302_right_eq box18909_10_gram303_checked box18909_10_gram316_checked

def box18909_10_gram292 : Tree 12 := .split 0 0x0 1 9 (83985919876865) box18909_10_gram293 box18909_10_gram302
private theorem box18909_10_gram292_checked : box18909_10_gram292.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram172_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram292_run box18909_10_gram292_left_eq box18909_10_gram292_right_eq box18909_10_gram293_checked box18909_10_gram302_checked

def box18909_10_gram172 : Tree 12 := .split 0 0x0 5 9 (131468231003864) box18909_10_gram173 box18909_10_gram292
private theorem box18909_10_gram172_checked : box18909_10_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram142_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram172_run box18909_10_gram172_left_eq box18909_10_gram172_right_eq box18909_10_gram173_checked box18909_10_gram292_checked

def box18909_10_gram142 : Tree 12 := .split 17 0x42103210215360525021823021303210215321303210215321303210215321303210 3 9 (-116128698489512) box18909_10_gram143 box18909_10_gram172
private theorem box18909_10_gram142_checked : box18909_10_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram142_run box18909_10_gram142_left_eq box18909_10_gram142_right_eq box18909_10_gram143_checked box18909_10_gram172_checked

def box18909_10_gram0 : Tree 12 := .split 20 0x21303210215321303210215321303210215321303210215321309571a47132514380814021303210 5 9 (65006945710788) box18909_10_gram1 box18909_10_gram142
private theorem box18909_10_gram0_checked : box18909_10_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_start = true :=
  Tree.checkToFrom_split_eq box18909_10_gram0_run box18909_10_gram0_left_eq box18909_10_gram0_right_eq box18909_10_gram1_checked box18909_10_gram142_checked

def box18909_10 : CoherenceTree 12 := .box box18909_10_gram0

theorem box18909_10_checked : box18909_10.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18909_10_gram0)
    box18909_10_start_eq box18909_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
