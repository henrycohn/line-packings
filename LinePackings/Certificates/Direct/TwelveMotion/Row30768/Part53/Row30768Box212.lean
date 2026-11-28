module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram15
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram50
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram59
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram67
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram76
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram89
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box212.box212_gram90

/-! # Motion replay on coherence interval 212
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box212_gram10 : Tree 12 := .split 401 0x43baa6b842974097b186a186b0a594856394a574a9649073a863964371437082867273816381b871b3718071b45150418731763184316431b031a03197b0b890b5907590a730a13043baa6b84097b186a186b0a594856394a5749073a863964371437082867273816381b871b3718071b451504187317631753184316431b031a03197b0b890b590a730a13043baa6b84097b186a186b0a594856394a5749073a8638053964371437082867273816381b871b371b451504187317631753184316431b031a031803197b0b890b590a73043baa6b84097b186a186b0a5819594856394a574215496839283918390839073a863805371437082867273816381b871b371b451504187317631753184316431b031803197b0b890b590a73043baa6b842974097b186b0a5819594856394a5749264326496839283918390839073a863805371437082867273816381b871b371b451504187317631753184316431b031803197b0b890b5903250a73043baa6b842974097b186b0a5819594856394a574918390839073a8638053714370828672b38173816381b871b451504187317631753184316431b031803197b0b890b590a73043baa6b84097b186b0a5819594856394a574326496839283918390839073a86380537082867273816381b871b3718071b451504187317631753184316431b031803197b0b890b590a7304097b186b0a5819594856394a57492643264715496839183908390737082867273816381b871b3718071504187317631753184316431b031803197b0b890b5907590a73042974097b186b0a5819594856394a5747154968392839183908390737082867273816381b3718071504187317631753184316431b031803197b0b890b5907590a7304097b186b0a5819594856394a5747154b8939183908370828672968173816381b3718071504187317631753184316431b031803197b0b590a7304097b1868195948563947154b8939183908370828672968173816381b871b371b0719451504187317631753184316431b031803175904097b186b8a581959485b89390839153a05380537143867273816381b3714351504187317631843180314031a1307310 3 5 (-138620960964472) box212_gram11 box212_gram12
private theorem box212_gram10_checked : box212_gram10.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram9_left = true :=
  Tree.checkToFrom_split_eq box212_gram10_run box212_gram10_left_eq box212_gram10_right_eq box212_gram11_checked box212_gram12_checked

def box212_gram13 : Tree 12 := .split 229 0x4297b186b0a57394a57471548672b89173816381b071763197b08790b5907590a730b186b0a57394a57471548672b89173816381b071763197b08790b5907590a730b186b0a573946394a574715496438672b89173816381b871b071763197b08790b5907590a730b186b0a573946394a574715496438672b89173816381b071763197b08790b5907590a730b186b0a573946394a57471548672b89173816381b0717631643197b08790b5907590a730b186b0a56394a5747154964376438672b89173816381b0717631643197b08790b5907590a730b186b0a594856394a574715492839183964376438672b89173816381b07176318431643197b08790b59075903280b186b0a56394a574715470828672b8916381b0717631803197b0b5907590a730b1868195948563947154918390839643764370828672b89173816381b871b071763184316431803197b087907590b18681956394918390839643714370828672b89173816381b871b07176316431803197b0b186b0a581959485639491839083714370828672b891968173816381b0719451a541873176318431643180315031b590b1868195b0a391839083a153805371438672b38173816381b07143515041873176314031 3 5 (-138620960964472) box212_gram14 box212_gram15
private theorem box212_gram13_checked : box212_gram13.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram9_right = true :=
  Tree.checkToFrom_split_eq box212_gram13_run box212_gram13_left_eq box212_gram13_right_eq box212_gram14_checked box212_gram15_checked

def box212_gram9 : Tree 12 := .split 15 0x8195809591839083714373816381819580957154b8939853915375439143 1 3 (34094564858600) box212_gram10 box212_gram13
private theorem box212_gram9_checked : box212_gram9.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram5_right = true :=
  Tree.checkToFrom_split_eq box212_gram9_run box212_gram9_left_eq box212_gram9_right_eq box212_gram10_checked box212_gram13_checked

def box212_gram5 : Tree 12 := .split 4 0x4351534150417310 3 5 (-142697093201165) box212_gram6 box212_gram9
private theorem box212_gram5_checked : box212_gram5.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram4_left = true :=
  Tree.checkToFrom_split_eq box212_gram5_run box212_gram5_left_eq box212_gram5_right_eq box212_gram6_checked box212_gram9_checked

def box212_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (40564139673771) box212_gram5 box212_gram16
private theorem box212_gram4_checked : box212_gram4.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram3_left = true :=
  Tree.checkToFrom_split_eq box212_gram4_run box212_gram4_left_eq box212_gram4_right_eq box212_gram5_checked box212_gram16_checked

def box212_gram19 : Tree 12 := .split 1 0x9853 1 3 (40564139673771) box212_gram20 box212_gram27
private theorem box212_gram19_checked : box212_gram19.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram3_right = true :=
  Tree.checkToFrom_split_eq box212_gram19_run box212_gram19_left_eq box212_gram19_right_eq box212_gram20_checked box212_gram27_checked

def box212_gram3 : Tree 12 := .split 0 0x0 3 5 (-134544828727779) box212_gram4 box212_gram19
private theorem box212_gram3_checked : box212_gram3.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram2_left = true :=
  Tree.checkToFrom_split_eq box212_gram3_run box212_gram3_left_eq box212_gram3_right_eq box212_gram4_checked box212_gram19_checked

def box212_gram2 : Tree 12 := .split 0 0x0 1 3 (53503289304113) box212_gram3 box212_gram36
private theorem box212_gram2_checked : box212_gram2.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram1_left = true :=
  Tree.checkToFrom_split_eq box212_gram2_run box212_gram2_left_eq box212_gram2_right_eq box212_gram3_checked box212_gram36_checked

def box212_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79381588564796) box212_gram2 box212_gram45
private theorem box212_gram1_checked : box212_gram1.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram0_left = true :=
  Tree.checkToFrom_split_eq box212_gram1_run box212_gram1_left_eq box212_gram1_right_eq box212_gram2_checked box212_gram45_checked

def box212_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92523509660672) box212_gram50 box212_gram59
private theorem box212_gram49_checked : box212_gram49.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram48_left = true :=
  Tree.checkToFrom_split_eq box212_gram49_run box212_gram49_left_eq box212_gram49_right_eq box212_gram50_checked box212_gram59_checked

def box212_gram66 : Tree 12 := .split 2 0x63813281 3 5 (-92523509660672) box212_gram67 box212_gram76
private theorem box212_gram66_checked : box212_gram66.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram48_right = true :=
  Tree.checkToFrom_split_eq box212_gram66_run box212_gram66_left_eq box212_gram66_right_eq box212_gram67_checked box212_gram76_checked

def box212_gram48 : Tree 12 := .split 0 0x0 1 3 (70335398251736) box212_gram49 box212_gram66
private theorem box212_gram48_checked : box212_gram48.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram47_left = true :=
  Tree.checkToFrom_split_eq box212_gram48_run box212_gram48_left_eq box212_gram48_right_eq box212_gram49_checked box212_gram66_checked

def box212_gram47 : Tree 12 := .split 0 0x0 3 5 (-70890669788258) box212_gram48 box212_gram89
private theorem box212_gram47_checked : box212_gram47.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram46_left = true :=
  Tree.checkToFrom_split_eq box212_gram47_run box212_gram47_left_eq box212_gram47_right_eq box212_gram48_checked box212_gram89_checked

def box212_gram46 : Tree 12 := .split 0 0x0 1 3 (113045806460043) box212_gram47 box212_gram90
private theorem box212_gram46_checked : box212_gram46.checkToFrom (encodedSigns sides) (finish box212Bounds) box212_gram0_right = true :=
  Tree.checkToFrom_split_eq box212_gram46_run box212_gram46_left_eq box212_gram46_right_eq box212_gram47_checked box212_gram90_checked

def box212_gram0 : Tree 12 := .split 9 0x65a8409784a6a18673943281759031909170 3 5 (-114156349533085) box212_gram1 box212_gram46
private theorem box212_gram0_checked : box212_gram0.checkToFrom (encodedSigns sides) (finish box212Bounds) box212Start = true :=
  Tree.checkToFrom_split_eq box212_gram0_run box212_gram0_left_eq box212_gram0_right_eq box212_gram1_checked box212_gram46_checked

def box212 : CoherenceTree 12 := .box box212_gram0

theorem box212_checked : box212.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box212Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box212Start_eq box212_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
