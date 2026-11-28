module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.box18909_7_gram282

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_7_gram42 : Tree 12 := .split 1 0x9051 3 9 (-60045264657685) box18909_7_gram43 box18909_7_gram78
private theorem box18909_7_gram42_checked : box18909_7_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram42_run box18909_7_gram42_left_eq box18909_7_gram42_right_eq box18909_7_gram43_checked box18909_7_gram78_checked

def box18909_7_gram41 : Tree 12 := .split 0 0x0 1 9 (82325648647194) box18909_7_gram42 box18909_7_gram101
private theorem box18909_7_gram41_checked : box18909_7_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram41_run box18909_7_gram41_left_eq box18909_7_gram41_right_eq box18909_7_gram42_checked box18909_7_gram101_checked

def box18909_7_gram19 : Tree 12 := .split 0 0x0 5 9 (-4351138556273) box18909_7_gram20 box18909_7_gram41
private theorem box18909_7_gram19_checked : box18909_7_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram19_run box18909_7_gram19_left_eq box18909_7_gram19_right_eq box18909_7_gram20_checked box18909_7_gram41_checked

def box18909_7_gram1 : Tree 12 := .split 12 0x321021538230213032107253215360529351502121303210 3 9 (-98943927842590) box18909_7_gram2 box18909_7_gram19
private theorem box18909_7_gram1_checked : box18909_7_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram1_run box18909_7_gram1_left_eq box18909_7_gram1_right_eq box18909_7_gram2_checked box18909_7_gram19_checked

def box18909_7_gram149 : Tree 12 := .split 1 0x6397 5 9 (94538186366529) box18909_7_gram150 box18909_7_gram169
private theorem box18909_7_gram149_checked : box18909_7_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram148_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram149_run box18909_7_gram149_left_eq box18909_7_gram149_right_eq box18909_7_gram150_checked box18909_7_gram169_checked

def box18909_7_gram148 : Tree 12 := .split 1 0x6194 3 9 (-67545793703079) box18909_7_gram149 box18909_7_gram180
private theorem box18909_7_gram148_checked : box18909_7_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram148_run box18909_7_gram148_left_eq box18909_7_gram148_right_eq box18909_7_gram149_checked box18909_7_gram180_checked

def box18909_7_gram189 : Tree 12 := .split 4 0x917474919174a971 3 9 (-67545793703079) box18909_7_gram190 box18909_7_gram207
private theorem box18909_7_gram189_checked : box18909_7_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram147_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram189_run box18909_7_gram189_left_eq box18909_7_gram189_right_eq box18909_7_gram190_checked box18909_7_gram207_checked

def box18909_7_gram147 : Tree 12 := .split 0 0x0 1 9 (82325648647194) box18909_7_gram148 box18909_7_gram189
private theorem box18909_7_gram147_checked : box18909_7_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram147_run box18909_7_gram147_left_eq box18909_7_gram147_right_eq box18909_7_gram148_checked box18909_7_gram189_checked

def box18909_7_gram262 : Tree 12 := .split 0 0x0 5 9 (162387493383870) box18909_7_gram263 box18909_7_gram282
private theorem box18909_7_gram262_checked : box18909_7_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram250_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram262_run box18909_7_gram262_left_eq box18909_7_gram262_right_eq box18909_7_gram263_checked box18909_7_gram282_checked

def box18909_7_gram250 : Tree 12 := .split 5 0x91747491917474919174 3 9 (-67545793703079) box18909_7_gram251 box18909_7_gram262
private theorem box18909_7_gram250_checked : box18909_7_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram242_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram250_run box18909_7_gram250_left_eq box18909_7_gram250_right_eq box18909_7_gram251_checked box18909_7_gram262_checked

def box18909_7_gram242 : Tree 12 := .split 0 0x0 1 9 (82325648647194) box18909_7_gram243 box18909_7_gram250
private theorem box18909_7_gram242_checked : box18909_7_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram242_run box18909_7_gram242_left_eq box18909_7_gram242_right_eq box18909_7_gram243_checked box18909_7_gram250_checked

def box18909_7_gram146 : Tree 12 := .split 0 0x0 5 9 (129833951895826) box18909_7_gram147 box18909_7_gram242
private theorem box18909_7_gram146_checked : box18909_7_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram146_run box18909_7_gram146_left_eq box18909_7_gram146_right_eq box18909_7_gram147_checked box18909_7_gram242_checked

def box18909_7_gram114 : Tree 12 := .split 18 0x605250212130421032102153823021303210215321303210215321303210215321303210 3 9 (-113944985933378) box18909_7_gram115 box18909_7_gram146
private theorem box18909_7_gram114_checked : box18909_7_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram114_run box18909_7_gram114_left_eq box18909_7_gram114_right_eq box18909_7_gram115_checked box18909_7_gram146_checked

def box18909_7_gram0 : Tree 12 := .split 22 0x213032102153213032102153213032102153213032102153213032102153a971325195314380814021303210 5 9 (59242420837233) box18909_7_gram1 box18909_7_gram114
private theorem box18909_7_gram0_checked : box18909_7_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_start = true :=
  Tree.checkToFrom_split_eq box18909_7_gram0_run box18909_7_gram0_left_eq box18909_7_gram0_right_eq box18909_7_gram1_checked box18909_7_gram114_checked

def box18909_7 : CoherenceTree 12 := .box box18909_7_gram0

theorem box18909_7_checked : box18909_7.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18909_7_gram0)
    box18909_7_start_eq box18909_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
