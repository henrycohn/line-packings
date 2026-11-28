module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram250
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram272
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram291
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram298
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram307
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram314
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram322
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram329
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram337
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram342
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram359
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram366
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram373
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram384
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram392
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram407
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram421
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram436
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram445
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.box21995_15_gram452

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_15_gram9 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box21995_15_gram10 box21995_15_gram25
private theorem box21995_15_gram9_checked : box21995_15_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram9_run box21995_15_gram9_left_eq box21995_15_gram9_right_eq box21995_15_gram10_checked box21995_15_gram25_checked

def box21995_15_gram5 : Tree 12 := .split 11 0x21303210213032102130321021303210805121505310 1 11 (51243314361844) box21995_15_gram6 box21995_15_gram9
private theorem box21995_15_gram5_checked : box21995_15_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram5_run box21995_15_gram5_left_eq box21995_15_gram5_right_eq box21995_15_gram6_checked box21995_15_gram9_checked

def box21995_15_gram46 : Tree 12 := .split 2 0xb310b051 0 5 (198955038082296) box21995_15_gram47 box21995_15_gram58
private theorem box21995_15_gram46_checked : box21995_15_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram46_run box21995_15_gram46_left_eq box21995_15_gram46_right_eq box21995_15_gram47_checked box21995_15_gram58_checked

def box21995_15_gram42 : Tree 12 := .split 8 0x32102153321021533210215321505310 1 11 (51243314361844) box21995_15_gram43 box21995_15_gram46
private theorem box21995_15_gram42_checked : box21995_15_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram42_run box21995_15_gram42_left_eq box21995_15_gram42_right_eq box21995_15_gram43_checked box21995_15_gram46_checked

def box21995_15_gram4 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box21995_15_gram5 box21995_15_gram42
private theorem box21995_15_gram4_checked : box21995_15_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram4_run box21995_15_gram4_left_eq box21995_15_gram4_right_eq box21995_15_gram5_checked box21995_15_gram42_checked

def box21995_15_gram70 : Tree 12 := .split 9 0x213032107053703221307385325021505310 1 11 (83293727974208) box21995_15_gram71 box21995_15_gram82
private theorem box21995_15_gram70_checked : box21995_15_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram70_run box21995_15_gram70_left_eq box21995_15_gram70_right_eq box21995_15_gram71_checked box21995_15_gram82_checked

def box21995_15_gram96 : Tree 12 := .split 0 0x0 0 5 (182839308731581) box21995_15_gram97 box21995_15_gram108
private theorem box21995_15_gram96_checked : box21995_15_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram96_run box21995_15_gram96_left_eq box21995_15_gram96_right_eq box21995_15_gram97_checked box21995_15_gram108_checked

def box21995_15_gram115 : Tree 12 := .split 0 0x0 0 5 (182839308731581) box21995_15_gram116 box21995_15_gram131
private theorem box21995_15_gram115_checked : box21995_15_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram115_run box21995_15_gram115_left_eq box21995_15_gram115_right_eq box21995_15_gram116_checked box21995_15_gram131_checked

def box21995_15_gram95 : Tree 12 := .split 2 0xb720b051 1 11 (83293727974208) box21995_15_gram96 box21995_15_gram115
private theorem box21995_15_gram95_checked : box21995_15_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram95_run box21995_15_gram95_left_eq box21995_15_gram95_right_eq box21995_15_gram96_checked box21995_15_gram115_checked

def box21995_15_gram69 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box21995_15_gram70 box21995_15_gram95
private theorem box21995_15_gram69_checked : box21995_15_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram69_run box21995_15_gram69_left_eq box21995_15_gram69_right_eq box21995_15_gram70_checked box21995_15_gram95_checked

def box21995_15_gram150 : Tree 12 := .split 14 0x21303210738582537532213032102130321073852130321021505310 1 11 (99318934780389) box21995_15_gram151 box21995_15_gram156
private theorem box21995_15_gram150_checked : box21995_15_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram150_run box21995_15_gram150_left_eq box21995_15_gram150_right_eq box21995_15_gram151_checked box21995_15_gram156_checked

def box21995_15_gram148 : Tree 12 := .split 0 0x0 0 5 (172095489164438) box21995_15_gram149 box21995_15_gram150
private theorem box21995_15_gram148_checked : box21995_15_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram148_run box21995_15_gram148_left_eq box21995_15_gram148_right_eq box21995_15_gram149_checked box21995_15_gram150_checked

def box21995_15_gram163 : Tree 12 := .split 11 0x21303210738575322130321021303210738521505310 1 11 (110002405984511) box21995_15_gram164 box21995_15_gram169
private theorem box21995_15_gram163_checked : box21995_15_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram163_run box21995_15_gram163_left_eq box21995_15_gram163_right_eq box21995_15_gram164_checked box21995_15_gram169_checked

def box21995_15_gram161 : Tree 12 := .split 0 0x0 0 5 (172095489164438) box21995_15_gram162 box21995_15_gram163
private theorem box21995_15_gram161_checked : box21995_15_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram161_run box21995_15_gram161_left_eq box21995_15_gram161_right_eq box21995_15_gram162_checked box21995_15_gram163_checked

def box21995_15_gram147 : Tree 12 := .split 7 0x2130321070322130321073852150 1 11 (104660670382450) box21995_15_gram148 box21995_15_gram161
private theorem box21995_15_gram147_checked : box21995_15_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram146_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram147_run box21995_15_gram147_left_eq box21995_15_gram147_right_eq box21995_15_gram148_checked box21995_15_gram161_checked

def box21995_15_gram175 : Tree 12 := .split 2 0x98b3b351 0 5 (182839308731581) box21995_15_gram176 box21995_15_gram191
private theorem box21995_15_gram175_checked : box21995_15_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram174_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram175_run box21995_15_gram175_left_eq box21995_15_gram175_right_eq box21995_15_gram176_checked box21995_15_gram191_checked

def box21995_15_gram200 : Tree 12 := .split 1 0x98b1 0 5 (182839308731581) box21995_15_gram201 box21995_15_gram212
private theorem box21995_15_gram200_checked : box21995_15_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram174_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram200_run box21995_15_gram200_left_eq box21995_15_gram200_right_eq box21995_15_gram201_checked box21995_15_gram212_checked

def box21995_15_gram174 : Tree 12 := .split 1 0x5310 1 11 (104660670382450) box21995_15_gram175 box21995_15_gram200
private theorem box21995_15_gram174_checked : box21995_15_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram146_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram174_run box21995_15_gram174_left_eq box21995_15_gram174_right_eq box21995_15_gram175_checked box21995_15_gram200_checked

def box21995_15_gram146 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box21995_15_gram147 box21995_15_gram174
private theorem box21995_15_gram146_checked : box21995_15_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram146_run box21995_15_gram146_left_eq box21995_15_gram146_right_eq box21995_15_gram147_checked box21995_15_gram174_checked

def box21995_15_gram68 : Tree 12 := .split 1 0x8051 1 11 (93977199178329) box21995_15_gram69 box21995_15_gram146
private theorem box21995_15_gram68_checked : box21995_15_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram68_run box21995_15_gram68_left_eq box21995_15_gram68_right_eq box21995_15_gram69_checked box21995_15_gram146_checked

def box21995_15_gram231 : Tree 12 := .split 0 0x0 0 5 (193583128298724) box21995_15_gram232 box21995_15_gram243
private theorem box21995_15_gram231_checked : box21995_15_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram221_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram231_run box21995_15_gram231_left_eq box21995_15_gram231_right_eq box21995_15_gram232_checked box21995_15_gram243_checked

def box21995_15_gram221 : Tree 12 := .split 1 0x8051 1 11 (83293727974208) box21995_15_gram222 box21995_15_gram231
private theorem box21995_15_gram221_checked : box21995_15_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram220_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram221_run box21995_15_gram221_left_eq box21995_15_gram221_right_eq box21995_15_gram222_checked box21995_15_gram231_checked

def box21995_15_gram220 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box21995_15_gram221 box21995_15_gram250
private theorem box21995_15_gram220_checked : box21995_15_gram220.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram219_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram220_run box21995_15_gram220_left_eq box21995_15_gram220_right_eq box21995_15_gram221_checked box21995_15_gram250_checked

def box21995_15_gram271 : Tree 12 := .split 2 0x98b3b351 0 5 (193583128298724) box21995_15_gram272 box21995_15_gram279
private theorem box21995_15_gram271_checked : box21995_15_gram271.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram270_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram271_run box21995_15_gram271_left_eq box21995_15_gram271_right_eq box21995_15_gram272_checked box21995_15_gram279_checked

def box21995_15_gram290 : Tree 12 := .split 1 0x98b1 0 5 (193583128298724) box21995_15_gram291 box21995_15_gram298
private theorem box21995_15_gram290_checked : box21995_15_gram290.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram270_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram290_run box21995_15_gram290_left_eq box21995_15_gram290_right_eq box21995_15_gram291_checked box21995_15_gram298_checked

def box21995_15_gram270 : Tree 12 := .split 2 0x80515310 1 11 (104660670382450) box21995_15_gram271 box21995_15_gram290
private theorem box21995_15_gram270_checked : box21995_15_gram270.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram269_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram270_run box21995_15_gram270_left_eq box21995_15_gram270_right_eq box21995_15_gram271_checked box21995_15_gram290_checked

def box21995_15_gram306 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box21995_15_gram307 box21995_15_gram314
private theorem box21995_15_gram306_checked : box21995_15_gram306.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram305_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram306_run box21995_15_gram306_left_eq box21995_15_gram306_right_eq box21995_15_gram307_checked box21995_15_gram314_checked

def box21995_15_gram321 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box21995_15_gram322 box21995_15_gram329
private theorem box21995_15_gram321_checked : box21995_15_gram321.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram305_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram321_run box21995_15_gram321_left_eq box21995_15_gram321_right_eq box21995_15_gram322_checked box21995_15_gram329_checked

def box21995_15_gram305 : Tree 12 := .split 6 0x802182532153321021505310 1 11 (104660670382450) box21995_15_gram306 box21995_15_gram321
private theorem box21995_15_gram305_checked : box21995_15_gram305.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram269_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram305_run box21995_15_gram305_left_eq box21995_15_gram305_right_eq box21995_15_gram306_checked box21995_15_gram321_checked

def box21995_15_gram269 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box21995_15_gram270 box21995_15_gram305
private theorem box21995_15_gram269_checked : box21995_15_gram269.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram219_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram269_run box21995_15_gram269_left_eq box21995_15_gram269_right_eq box21995_15_gram270_checked box21995_15_gram305_checked

def box21995_15_gram219 : Tree 12 := .split 0 0x0 1 11 (93977199178329) box21995_15_gram220 box21995_15_gram269
private theorem box21995_15_gram219_checked : box21995_15_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram219_run box21995_15_gram219_left_eq box21995_15_gram219_right_eq box21995_15_gram220_checked box21995_15_gram269_checked

def box21995_15_gram67 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box21995_15_gram68 box21995_15_gram219
private theorem box21995_15_gram67_checked : box21995_15_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram67_run box21995_15_gram67_left_eq box21995_15_gram67_right_eq box21995_15_gram68_checked box21995_15_gram219_checked

def box21995_15_gram3 : Tree 12 := .split 0 0x0 1 11 (72610256770087) box21995_15_gram4 box21995_15_gram67
private theorem box21995_15_gram3_checked : box21995_15_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram3_run box21995_15_gram3_left_eq box21995_15_gram3_right_eq box21995_15_gram4_checked box21995_15_gram67_checked

def box21995_15_gram1 : Tree 12 := .split 7 0x5021213032102153213032102153 0 5 (166723579380867) box21995_15_gram2 box21995_15_gram3
private theorem box21995_15_gram1_checked : box21995_15_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram1_run box21995_15_gram1_left_eq box21995_15_gram1_right_eq box21995_15_gram2_checked box21995_15_gram3_checked

def box21995_15_gram358 : Tree 12 := .split 2 0x98b3b351 0 5 (182839308731581) box21995_15_gram359 box21995_15_gram366
private theorem box21995_15_gram358_checked : box21995_15_gram358.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram357_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram358_run box21995_15_gram358_left_eq box21995_15_gram358_right_eq box21995_15_gram359_checked box21995_15_gram366_checked

def box21995_15_gram357 : Tree 12 := .split 0 0x0 1 11 (126027612790693) box21995_15_gram358 box21995_15_gram373
private theorem box21995_15_gram357_checked : box21995_15_gram357.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram341_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram357_run box21995_15_gram357_left_eq box21995_15_gram357_right_eq box21995_15_gram358_checked box21995_15_gram373_checked

def box21995_15_gram341 : Tree 12 := .split 0 0x0 0 5 (177467398948010) box21995_15_gram342 box21995_15_gram357
private theorem box21995_15_gram341_checked : box21995_15_gram341.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram340_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram341_run box21995_15_gram341_left_eq box21995_15_gram341_right_eq box21995_15_gram342_checked box21995_15_gram357_checked

def box21995_15_gram340 : Tree 12 := .split 1 0x8051 1 11 (136711083994814) box21995_15_gram341 box21995_15_gram384
private theorem box21995_15_gram340_checked : box21995_15_gram340.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram339_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram340_run box21995_15_gram340_left_eq box21995_15_gram340_right_eq box21995_15_gram341_checked box21995_15_gram384_checked

def box21995_15_gram391 : Tree 12 := .split 1 0x8051 1 11 (126027612790693) box21995_15_gram392 box21995_15_gram407
private theorem box21995_15_gram391_checked : box21995_15_gram391.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram390_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram391_run box21995_15_gram391_left_eq box21995_15_gram391_right_eq box21995_15_gram392_checked box21995_15_gram407_checked

def box21995_15_gram420 : Tree 12 := .split 4 0x809191b07385b051 1 11 (126027612790693) box21995_15_gram421 box21995_15_gram436
private theorem box21995_15_gram420_checked : box21995_15_gram420.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram390_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram420_run box21995_15_gram420_left_eq box21995_15_gram420_right_eq box21995_15_gram421_checked box21995_15_gram436_checked

def box21995_15_gram390 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box21995_15_gram391 box21995_15_gram420
private theorem box21995_15_gram390_checked : box21995_15_gram390.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram389_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram390_run box21995_15_gram390_left_eq box21995_15_gram390_right_eq box21995_15_gram391_checked box21995_15_gram420_checked

def box21995_15_gram389 : Tree 12 := .split 0 0x0 1 11 (136711083994814) box21995_15_gram390 box21995_15_gram445
private theorem box21995_15_gram389_checked : box21995_15_gram389.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram339_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram389_run box21995_15_gram389_left_eq box21995_15_gram389_right_eq box21995_15_gram390_checked box21995_15_gram445_checked

def box21995_15_gram339 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box21995_15_gram340 box21995_15_gram389
private theorem box21995_15_gram339_checked : box21995_15_gram339.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram338_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram339_run box21995_15_gram339_left_eq box21995_15_gram339_right_eq box21995_15_gram340_checked box21995_15_gram389_checked

def box21995_15_gram338 : Tree 12 := .split 0 0x0 1 11 (158078026403057) box21995_15_gram339 box21995_15_gram452
private theorem box21995_15_gram338_checked : box21995_15_gram338.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram336_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram338_run box21995_15_gram338_left_eq box21995_15_gram338_right_eq box21995_15_gram339_checked box21995_15_gram452_checked

def box21995_15_gram336 : Tree 12 := .split 7 0x5021213032102153213032102153 0 5 (166723579380867) box21995_15_gram337 box21995_15_gram338
private theorem box21995_15_gram336_checked : box21995_15_gram336.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram336_run box21995_15_gram336_left_eq box21995_15_gram336_right_eq box21995_15_gram337_checked box21995_15_gram338_checked

def box21995_15_gram0 : Tree 12 := .split 7 0x8051502121303210215321303210 1 11 (115344141586572) box21995_15_gram1 box21995_15_gram336
private theorem box21995_15_gram0_checked : box21995_15_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_start = true :=
  Tree.checkToFrom_split_eq box21995_15_gram0_run box21995_15_gram0_left_eq box21995_15_gram0_right_eq box21995_15_gram1_checked box21995_15_gram336_checked

def box21995_15 : CoherenceTree 12 := .box box21995_15_gram0

theorem box21995_15_checked : box21995_15.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21995_15_gram0)
    box21995_15_start_eq box21995_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
