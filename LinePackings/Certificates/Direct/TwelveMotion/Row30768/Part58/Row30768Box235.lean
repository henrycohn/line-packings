module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram17
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram22
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram25
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram34
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram35
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram40
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram42
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram47
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram50
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram59
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram65
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram70
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram81
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram89
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram100
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram119
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box235.box235_gram120

/-! # Motion replay on coherence interval 235
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box235_gram15 : Tree 12 := .split 301 0x43baa6b892a852a84297b186b0a594856394a574a2649264a0537143708286729681b38173816381b871b4515041763184316431b031403197b0b8908790b5907590a250a73043baa6b892a852a84297b186b0a594856394a574a2649264a0537143708286729681b38173816381b871b4515041763184316431b031403197b0b8908790b5907590a250a73043baa6b892a852a84297b186b0a594856394a574a2649264a053714370828672b38173816381b871b4515041763184316431b031403197b0b8908790b5907590a250a73043baa6b892a852a84297b186b0a56394a574a26492647143708286729681b38173816381b871b4517631b03197b0b8908790b5907590a250a730a6b892a852a84297b186b0a594856394a5747143708286729681b38173816381b871763184316431b03197b0b8908790b5907590b186b0a56394a5747143708286729681b38173816381b87176316431b031803197b0b8908790b5907590a25092a852a8b186b0a5819594856394a574a2649264918390837143708286729681b38173816381b871763184316431b031803197b0b890b5907590a730a6b84297b186b0a5819594856394a57491839083714386729681b38173816381b871763184316431b03197b0b890b5907590714370828672b38173816381b87187317631b0318031b186b0a5819594856394a57491839083a863a053714386729681b38173816381b871504187317631843164318031403197b0b890b5907590a730a6b8b186b0a5819594856394a57491839083a0537143708286724351504187317631753184316431b03180315031403197b0 3 5 (-139048479025561) box235_gram16 box235_gram17
private theorem box235_gram15_checked : box235_gram15.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram13_right = true :=
  Tree.checkToFrom_split_eq box235_gram15_run box235_gram15_left_eq box235_gram15_right_eq box235_gram16_checked box235_gram17_checked

def box235_gram13 : Tree 12 := .split 159 0xb18632642154a05386726381b87150417631b89042974097b186b0a5809563949264867296816381b871504176316431b03197b0b890b59092a842974097b186b0a580956394a57486729681b38173816381b8715041873176316431b03197b0b890b590a730a23092a84097b186b0a58195948563949264326491839083a863714370828672968173816381b871845150418731763184316431b03197b0b890b5904097b186b0a58195809594856394a574a964918396817381638197b0b890b5903250a730a23090837143708286727381b8718451504187317631753184316431b0314097b1868195809594856394326480a3a8939183908371438672968173816381b87194518451a8318731763184316431b3a581958095a9859485b893a89391839083a9539853a153a053714386727381b37143518731763197b0 1 3 (32351156231478) box235_gram14 box235_gram15
private theorem box235_gram13_checked : box235_gram13.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram12_left = true :=
  Tree.checkToFrom_split_eq box235_gram13_run box235_gram13_left_eq box235_gram13_right_eq box235_gram14_checked box235_gram15_checked

def box235_gram12 : Tree 12 := .split 25 0x6381b071b03180314097b18681957154b893918390838053708286727381b371504187317631753197b0b031803140317310 3 5 (-137099720458767) box235_gram13 box235_gram18
private theorem box235_gram12_checked : box235_gram12.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram11_left = true :=
  Tree.checkToFrom_split_eq box235_gram12_run box235_gram12_left_eq box235_gram12_right_eq box235_gram13_checked box235_gram18_checked

def box235_gram21 : Tree 12 := .split 8 0x91839083a15371436081435180315031 3 5 (-137099720458767) box235_gram22 box235_gram25
private theorem box235_gram21_checked : box235_gram21.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram11_right = true :=
  Tree.checkToFrom_split_eq box235_gram21_run box235_gram21_left_eq box235_gram21_right_eq box235_gram22_checked box235_gram25_checked

def box235_gram11 : Tree 12 := .split 48 0x5041409797b0b0a390837082b381b0718195715491838053b8915041873175904097b186819594859183908380538672b891738176317154b1868195809584939183908373816381504187317590819580959485b89384939183985381537543 1 3 (35537263684012) box235_gram12 box235_gram21
private theorem box235_gram11_checked : box235_gram11.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram5_right = true :=
  Tree.checkToFrom_split_eq box235_gram11_run box235_gram11_left_eq box235_gram11_right_eq box235_gram12_checked box235_gram21_checked

def box235_gram5 : Tree 12 := .split 3 0x534140317310 3 5 (-140997237592355) box235_gram6 box235_gram11
private theorem box235_gram5_checked : box235_gram5.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram4_left = true :=
  Tree.checkToFrom_split_eq box235_gram5_run box235_gram5_left_eq box235_gram5_right_eq box235_gram6_checked box235_gram11_checked

def box235_gram4 : Tree 12 := .split 2 0xb3a5a053 1 3 (41909478589081) box235_gram5 box235_gram28
private theorem box235_gram4_checked : box235_gram4.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram3_left = true :=
  Tree.checkToFrom_split_eq box235_gram4_run box235_gram4_left_eq box235_gram4_right_eq box235_gram5_checked box235_gram28_checked

def box235_gram33 : Tree 12 := .split 23 0xb1868195b8939183867273816381b371763181957154918370827590b3a581958095918390839853a153a0538053 1 3 (35537263684012) box235_gram34 box235_gram35
private theorem box235_gram33_checked : box235_gram33.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram32_left = true :=
  Tree.checkToFrom_split_eq box235_gram33_run box235_gram33_left_eq box235_gram33_right_eq box235_gram34_checked box235_gram35_checked

def box235_gram32 : Tree 12 := .split 50 0x43a68195715491838672738163818731763175316431917043a68195715491837082867273816381873176317531643181959183867273816381873176318195918373816381819571549183753175908195918390838053809543515041803140317310 3 5 (-123388032798190) box235_gram33 box235_gram40
private theorem box235_gram32_checked : box235_gram32.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram31_left = true :=
  Tree.checkToFrom_split_eq box235_gram32_run box235_gram32_left_eq box235_gram32_right_eq box235_gram33_checked box235_gram40_checked

def box235_gram41 : Tree 12 := .split 2 0x50414031 3 5 (-123388032798190) box235_gram42 box235_gram47
private theorem box235_gram41_checked : box235_gram41.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram31_right = true :=
  Tree.checkToFrom_split_eq box235_gram41_run box235_gram41_left_eq box235_gram41_right_eq box235_gram42_checked box235_gram47_checked

def box235_gram31 : Tree 12 := .split 1 0x9853 1 3 (41909478589081) box235_gram32 box235_gram41
private theorem box235_gram31_checked : box235_gram31.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram3_right = true :=
  Tree.checkToFrom_split_eq box235_gram31_run box235_gram31_left_eq box235_gram31_right_eq box235_gram32_checked box235_gram41_checked

def box235_gram3 : Tree 12 := .split 0 0x0 3 5 (-133202203325179) box235_gram4 box235_gram31
private theorem box235_gram3_checked : box235_gram3.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram2_left = true :=
  Tree.checkToFrom_split_eq box235_gram3_run box235_gram3_left_eq box235_gram3_right_eq box235_gram4_checked box235_gram31_checked

def box235_gram2 : Tree 12 := .split 0 0x0 1 3 (54653908399218) box235_gram3 box235_gram50
private theorem box235_gram2_checked : box235_gram2.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram1_left = true :=
  Tree.checkToFrom_split_eq box235_gram2_run box235_gram2_left_eq box235_gram2_right_eq box235_gram3_checked box235_gram50_checked

def box235_gram1 : Tree 12 := .split 3 0xb3a563a53250 1 3 (80142768019493) box235_gram2 box235_gram59
private theorem box235_gram1_checked : box235_gram1.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram0_left = true :=
  Tree.checkToFrom_split_eq box235_gram1_run box235_gram1_left_eq box235_gram1_right_eq box235_gram2_checked box235_gram59_checked

def box235_gram64 : Tree 12 := .split 3 0x9183b3a59853 1 3 (50163171344650) box235_gram65 box235_gram70
private theorem box235_gram64_checked : box235_gram64.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram63_left = true :=
  Tree.checkToFrom_split_eq box235_gram64_run box235_gram64_left_eq box235_gram64_right_eq box235_gram65_checked box235_gram70_checked

def box235_gram63 : Tree 12 := .split 2 0x73106310 3 5 (-92471658898137) box235_gram64 box235_gram81
private theorem box235_gram63_checked : box235_gram63.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram62_left = true :=
  Tree.checkToFrom_split_eq box235_gram63_run box235_gram63_left_eq box235_gram63_right_eq box235_gram64_checked box235_gram81_checked

def box235_gram88 : Tree 12 := .split 2 0x63813281 3 5 (-92471658898137) box235_gram89 box235_gram100
private theorem box235_gram88_checked : box235_gram88.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram62_right = true :=
  Tree.checkToFrom_split_eq box235_gram88_run box235_gram88_left_eq box235_gram88_right_eq box235_gram89_checked box235_gram100_checked

def box235_gram62 : Tree 12 := .split 0 0x0 1 3 (71161293910356) box235_gram63 box235_gram88
private theorem box235_gram62_checked : box235_gram62.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram61_left = true :=
  Tree.checkToFrom_split_eq box235_gram62_run box235_gram62_left_eq box235_gram62_right_eq box235_gram63_checked box235_gram88_checked

def box235_gram61 : Tree 12 := .split 0 0x0 3 5 (-71369455525073) box235_gram62 box235_gram119
private theorem box235_gram61_checked : box235_gram61.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram60_left = true :=
  Tree.checkToFrom_split_eq box235_gram61_run box235_gram61_left_eq box235_gram61_right_eq box235_gram62_checked box235_gram119_checked

def box235_gram60 : Tree 12 := .split 0 0x0 1 3 (113157539041769) box235_gram61 box235_gram120
private theorem box235_gram60_checked : box235_gram60.checkToFrom (encodedSigns sides) (finish box235Bounds) box235_gram0_right = true :=
  Tree.checkToFrom_split_eq box235_gram60_run box235_gram60_left_eq box235_gram60_right_eq box235_gram61_checked box235_gram120_checked

def box235_gram0 : Tree 12 := .split 7 0x65a8409784a6a186739431909170 3 5 (-113573862271201) box235_gram1 box235_gram60
private theorem box235_gram0_checked : box235_gram0.checkToFrom (encodedSigns sides) (finish box235Bounds) box235Start = true :=
  Tree.checkToFrom_split_eq box235_gram0_run box235_gram0_left_eq box235_gram0_right_eq box235_gram1_checked box235_gram60_checked

def box235 : CoherenceTree 12 := .box box235_gram0

theorem box235_checked : box235.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box235Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box235Start_eq box235_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
