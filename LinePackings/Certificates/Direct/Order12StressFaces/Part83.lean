module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Box15

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22591Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjGk,blc,clJEh,cgK,dKL,dGe,eHI,fIg",12,0x85000a04002140004040408401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x39843,0x5dda54,0x35e53,0x126de065,0x11b32675,0xa3da84,0x36483,0x4d893,0x63aa94]⟩

def row22591Orientation : OrientationData 12 := .signed 0x1b2449349af0000000000000000000000000000000000000000000051231c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,17,1⟩,⟨7,15,17,22,2⟩,⟨10,11,12,4,10⟩,⟨1,19,14,21,0⟩,⟨1,9,21,16,0⟩,⟨1,14,16,6,0⟩,⟨6,17,18,8,2⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨15,18,19,12,7⟩,⟨9,12,11,23,3⟩]

def row22591Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨8, [2, 18, 13, 20], 2⟩,
    .sector ⟨18, [6, 13, 8], 1⟩]

def tree22591 : CoherenceTree 12 := .box (.close 9 0x943043104396409663946094906443616310)

set_option maxHeartbeats 2000000 in
theorem tree22591_checked : tree22591.withAngles (PackedGram.pattern row22591Code.edges)
    (row22591Orientation : OrientationData 12).signs row22591Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22591 : FaceCase 12 Order12.bounds tab12 where
  index := 22591
  code := row22591Code
  orientation := row22591Orientation
  cuts := row22591Cuts
  tree := tree22591
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22591_checked

def row22603Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,cJh,cgEl,dlj,diKGe,fLJ,hKi",12,0x850002010012140004048400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0xc9d1445,0x39843,0xbac9a55,0x35e53,0x4a063,0x46673,0x7b6484,0x9b1c94,0x956d04,0xbd2714]⟩

def row22603Orientation : OrientationData 12 := .unsigned

def row22603Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨18, [6, 16, 21, 13, 8], 3⟩,
    .sector ⟨18, [16, 21, 13, 8, 6], 2⟩,
    .sector ⟨18, [16, 21, 13, 8, 6], 3⟩,
    .sector ⟨18, [13, 8, 6, 16, 21], 1⟩]

def tree22603 : CoherenceTree 12 := .box (.close 6 0x613063106094618490646490)

set_option maxHeartbeats 2000000 in
theorem tree22603_checked : tree22603.withAngles (PackedGram.pattern row22603Code.edges)
    (row22603Orientation : OrientationData 12).signs row22603Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22603 : FaceCase 12 Order12.bounds tab12 where
  index := 22603
  code := row22603Code
  orientation := row22603Orientation
  cuts := row22603Cuts
  tree := tree22603
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22603_checked

def tree22604 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box22604_0) (box22604_1)) (.split (204896190859312) (box22604_2) (box22604_3))) (.split (206004498580110) (.split (205635062673177) (box22604_4) (box22604_5)) (.split (206373934487043) (box22604_6) (box22604_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22604_8) (box22604_9)) (.split (207851678114774) (box22604_10) (box22604_11))) (.split (208959985835573) (.split (208590549928640) (box22604_12) (box22604_13)) (.split (209329421742506) (box22604_14) (box22604_15))))

theorem tree22604_checked : tree22604.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22604_0_checked box22604_1_checked) (CoherenceTree.withAngles_split_of box22604_2_checked box22604_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22604_4_checked box22604_5_checked) (CoherenceTree.withAngles_split_of box22604_6_checked box22604_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22604_8_checked box22604_9_checked) (CoherenceTree.withAngles_split_of box22604_10_checked box22604_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22604_12_checked box22604_13_checked) (CoherenceTree.withAngles_split_of box22604_14_checked box22604_15_checked))))

def case22604 : FaceCase 12 Order12.bounds tab12 where
  index := 22604
  code := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckIJ,cEl,dlG,dGe,fLg,hKi",12,0x850000050002140204008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x936064,0x8b2674,0x8de8c4,0xada0d4]⟩
  orientation := row22604Orientation
  cuts := row22604Cuts
  tree := tree22604
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22604_checked

def row22605Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckIJ,cEl,dlGj,diGe,fLg,hKi",12,0x850000050012140204008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x4a063,0x46673,0x4e2c3,0x8de8c4,0xada0d4,0x424d3]⟩

def row22605Orientation : OrientationData 12 := .signed 0x20e2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004868080000040680800000204008000000000000000000000000000000000000000000000000000000078948000000000000000017a048000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,17,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,19,18,13,5⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨17,16,17,12,19⟩,⟨11,8,19,9,3⟩]

def row22605Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨18,6,16,13⟩]

def tree22605 : CoherenceTree 12 := .split (206743370393976) (.box (.close 10 0x1063615221606540613021306183547164903280)) (.box (.close 11 0x10636152213032106573768121606130618373827351))

set_option maxHeartbeats 2000000 in
theorem tree22605_checked : tree22605.withAngles (PackedGram.pattern row22605Code.edges)
    (row22605Orientation : OrientationData 12).signs row22605Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22605 : FaceCase 12 Order12.bounds tab12 where
  index := 22605
  code := row22605Code
  orientation := row22605Orientation
  cuts := row22605Cuts
  tree := tree22605
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22605_checked

def row22606Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckIJ,cEl,dlKG,dGe,fLIg,hKi",12,0x850000850002140204008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x936064,0x8b2674,0x468c3,0x560d3,0x56d03,0x5e913]⟩

def row22606Orientation : OrientationData 12 := .signed 0x122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,19,23,20,2⟩,⟨10,16,20,12,4⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,8,19,9,3⟩,⟨18,17,21,16,13⟩]

def row22606Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨20, [10, 23, 17, 12], 2⟩]

def tree22606 : CoherenceTree 12 := .split (206743370393976) (.box (.close 8 0x50323251532150212130321032852185)) (.box (.close 11 0x82535382853232102185825321533251328521852130))

set_option maxHeartbeats 2000000 in
theorem tree22606_checked : tree22606.withAngles (PackedGram.pattern row22606Code.edges)
    (row22606Orientation : OrientationData 12).signs row22606Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22606 : FaceCase 12 Order12.bounds tab12 where
  index := 22606
  code := row22606Code
  orientation := row22606Orientation
  cuts := row22606Cuts
  tree := tree22606
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22606_checked

def row22608Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckIJ,cJEl,dlG,dGHe,fLg,hKi",12,0x85000005000a140204008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0x74d844,0x5d5a54,0x6c9e54,0x936064,0x8b2674,0x3e483,0x4dc93,0x8de8c4,0xada0d4]⟩

def row22608Orientation : OrientationData 12 := .signed 0x1f24440000008e9b000000000000000000000000000066c230000000000000000000000000000000000000000000000000044891c000000000009184700000000000000000000000000000000000000071a0220e20800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048680800000000000000000000000000000000000000000000000000000000000014f4200000000000078948000000000000000017a04800000133882000001700c200000071002000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841000000508010000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨16,13,18,15,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,17,19,14,4⟩,⟨9,12,11,21,3⟩,⟨9,8,9,3,7⟩]

def row22608Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨14, [4, 19, 9, 22], 1⟩,
    .sector ⟨14, [4, 19, 9, 22], 2⟩,
    .sector ⟨18, [6, 13, 15, 8], 2⟩,
    .sector ⟨18, [13, 15, 8, 6], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩]

def tree22608 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.box (.close 67 0x9175719495749174917395627532713253413241654021304310321071949274917491732173407254627132703240514231502192402130321071949174217354624231654021303210217343915471213032107194917421735021213032107194917421532130321071949174215321303210719470949174715491732153327021303210)) (.split (206004498580110) (.box (.close 29 0x43212130431032102173407270324231213032102173439121303210719491742153213032107194709491747154917321535471327021303210)) (.box (.close 33 0x432121304310321021734072423121303210719491742173703243912130321071949174217321303210719491742153213032877194709491747154917387323270)))) (.split (208221114021707) (.split (207482242207841) (.box (.close 47 0x20744072704270324051324142315021213043103210217340725462703242317031654021303210217343915471502121303210719491742173213032107194917421732130321071949174215321303287719491747154917387323270)) (.box (.close 109 0x7195917491739562953275327132327153419240213073204310321042977194709492749174217390724072713270324051423150216540924091402130321071947094927491732173907240725462713270324051423150216540213032107194709492742173407254627032439140514231502165402130321091742173546243919281423170315021654021309810321071949174217321303210719491742173803243915471502121303210719491742173213032107194917421732130328771949174873232877194917471549173873254713270))) (.split (208959985835573) (.box (.close 30 0x917491737132732121303210719491742173321071949174217373822130328771949174827391737382873232877194917471548273917387323270)) (.box (.close 18 0x732121303210719491749173217373822130328771949174715482739173738287323270))))

set_option maxHeartbeats 2000000 in
theorem tree22608_checked : tree22608.withAngles (PackedGram.pattern row22608Code.edges)
    (row22608Orientation : OrientationData 12).signs row22608Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22608 : FaceCase 12 Order12.bounds tab12 where
  index := 22608
  code := row22608Code
  orientation := row22608Orientation
  cuts := row22608Cuts
  tree := tree22608
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22608_checked

def row22610Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJ,cEi,dhl,dlGe,fLg,iKj",12,0x940000050002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2a978bd027,0x3cd234,0x25d0b55637,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x95a064,0x8de674,0x9de8c4,0xada4d4]⟩

def row22610Orientation : OrientationData 12 := .signed 0x6392c00000000000000000000000000000000000000078948000000000000000017a048000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841404504000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,17,1⟩,⟨7,15,17,23,2⟩,⟨7,16,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,16,0⟩,⟨1,14,16,6,0⟩,⟨13,17,18,13,5⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩]

def row22610Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨16, [6, 14, 22], 1⟩,
    .sector ⟨18, [6, 22, 13, 8], 2⟩]

def tree22610 : CoherenceTree 12 := .split (206743370393976) (.box (.close 24 0x605265325061603150216540213032106152547150212160654061302130321061747653715354717351649021303210)) (.box (.split 4 0x5471765371537351 4 6 (-147238083961723) (.close 4 0x4096609490646490) (.split 2 0x61746490 1 6 (-642218676774) (.close 3 0x316061306310) (.close 16 0x6153536263526152653265103210615265402130321050212130321021606130))))

set_option maxHeartbeats 2000000 in
theorem tree22610_checked : tree22610.withAngles (PackedGram.pattern row22610Code.edges)
    (row22610Orientation : OrientationData 12).signs row22610Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22610 : FaceCase 12 Order12.bounds tab12 where
  index := 22610
  code := row22610Code
  orientation := row22610Orientation
  cuts := row22610Cuts
  tree := tree22610
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22610_checked

def row22611Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJ,cEi,dhl,dlKGe,fLJg,iKj",12,0x940002050002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2a978bd027,0x3cd234,0x25d0b55637,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x95a064,0x8de674,0x4e8c3,0x564d3,0x56d23,0x5e933]⟩

def row22611Orientation : OrientationData 12 := .unsigned

def row22611Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨18, [13, 8, 6, 22, 21], 1⟩]

def tree22611 : CoherenceTree 12 := .box (.close 6 0x409660949064409660946490)

set_option maxHeartbeats 2000000 in
theorem tree22611_checked : tree22611.withAngles (PackedGram.pattern row22611Code.edges)
    (row22611Orientation : OrientationData 12).signs row22611Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22611 : FaceCase 12 Order12.bounds tab12 where
  index := 22611
  code := row22611Code
  orientation := row22611Orientation
  cuts := row22611Cuts
  tree := tree22611
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22611_checked

def row22612Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJ,cEl,dlKj,diGe,fLIg,hKi",12,0x850000850012140004008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x4a063,0x46673,0x9c68c4,0xac24d4,0x56d03,0x5e913]⟩

def row22612Orientation : OrientationData 12 := .signed 0x17aa8800000000000000000000000000016514b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078948000000000000000017a048000000000000000000000000000071002000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,19,23,20,2⟩,⟨10,16,20,12,4⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,17,18,13,5⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,8,19,9,3⟩]

def row22612Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨14, [4, 9, 22], 2⟩,
    .sector ⟨14, [9, 22, 4], 1⟩,
    .sector ⟨16, [6, 22, 21, 18], 2⟩,
    .sector ⟨16, [22, 21, 18, 6], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 3⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩,
    .sector ⟨18, [13, 8, 6, 16], 1⟩,
    .sector ⟨20, [10, 23, 17, 12], 2⟩,
    .sector ⟨20, [23, 17, 12, 10], 2⟩,
    .sector ⟨22, [14, 21, 16], 1⟩]

def tree22612 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x605465a354816490)) (.box (.split 12 0x32102130321050412130321065a74385b062548154717351 0 11 (1814833612268) (.close 8 0x9430431090b6409664b0b690b490b960) (.split 0 0x0 5 6 (147238083961723) (.close 15 0x7652763275326532325153212130732032a676a5a265706565a350637652) (.close 3 0x53a663a565a3))))

set_option maxHeartbeats 2000000 in
theorem tree22612_checked : tree22612.withAngles (PackedGram.pattern row22612Code.edges)
    (row22612Orientation : OrientationData 12).signs row22612Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22612 : FaceCase 12 Order12.bounds tab12 where
  index := 22612
  code := row22612Code
  orientation := row22612Orientation
  cuts := row22612Cuts
  tree := tree22612
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22612_checked

def row22614Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJ,cEl,dlj,diGe,fLg,hKi",12,0x850000050012140004008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x4a063,0x46673,0x138de8c5,0x15b424d5]⟩

def row22614Orientation : OrientationData 12 := .signed 0x6392c000000000000000000000014f4200000000000078948000000000000000017a048000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,16,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,17,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,8,19,9,3⟩]

def row22614Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 3⟩,
    .sector ⟨18, [13, 8, 6, 16], 1⟩]

def tree22614 : CoherenceTree 12 := .split (206743370393976) (.box (.split 11 0x65402130321054715041213032106174715454716490 1 6 (-728273631817) (.close 2 0x31606130) (.close 4 0x6031615221606130))) (.box (.split 2 0x54717154 4 6 (-147238083961723) (.close 4 0x4096609490646490) (.split 3 0x436061746490 1 6 (-642218676774) (.close 2 0x64316130) (.close 17 0x61535362635261526532651032106152502165402130321050212130321021606130))))

set_option maxHeartbeats 2000000 in
theorem tree22614_checked : tree22614.withAngles (PackedGram.pattern row22614Code.edges)
    (row22614Orientation : OrientationData 12).signs row22614Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22614 : FaceCase 12 Order12.bounds tab12 where
  index := 22614
  code := row22614Code
  orientation := row22614Orientation
  cuts := row22614Cuts
  tree := tree22614
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22614_checked

def row22615Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJ,cEl,dlj,diKGe,fLJg,hKi",12,0x850002050012140004008400401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x4a063,0x46673,0x4e8c3,0x564d3,0x956d04,0xbd2714]⟩

def row22615Orientation : OrientationData 12 := .unsigned

def row22615Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨18, [6, 16, 21, 13, 8], 3⟩,
    .sector ⟨18, [16, 21, 13, 8, 6], 2⟩,
    .sector ⟨18, [16, 21, 13, 8, 6], 3⟩,
    .sector ⟨18, [13, 8, 6, 16, 21], 1⟩]

def tree22615 : CoherenceTree 12 := .box (.close 6 0x613063106094618490646490)

set_option maxHeartbeats 2000000 in
theorem tree22615_checked : tree22615.withAngles (PackedGram.pattern row22615Code.edges)
    (row22615Orientation : OrientationData 12).signs row22615Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22615 : FaceCase 12 Order12.bounds tab12 where
  index := 22615
  code := row22615Code
  orientation := row22615Orientation
  cuts := row22615Cuts
  tree := tree22615
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22615_checked

def row22616Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkc,ckJh,cgEi,dhl,dlGe,fLg,iKj",12,0x940000050002140404048400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2a978bd027,0x3cd234,0x25d0b55637,0x651444,0x39843,0x5d5a54,0x35e53,0x95a064,0x8de674,0x7b6484,0x9b1c94,0x9de8c4,0xada4d4]⟩

def row22616Orientation : OrientationData 12 := .signed 0x277a4c000005f4ba00000000000000000000000000000000000000000000000000593bcc0000000000134acf00000000000000001bc5e800000000000000000b40cf0000000000000000000000000000bbd080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017aa8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed944000001f24440000000000000000000000000001b2444000000000000000000000000000000000000000000000000051231c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406808000000000000000000000043db1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,15,2⟩,⟨7,5,15,17,1⟩,⟨7,15,17,23,2⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,16,0⟩,⟨1,14,16,6,0⟩,⟨16,19,18,13,8⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨18,17,19,12,9⟩,⟨9,12,11,21,3⟩]

def row22616Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 20, 19, 14], 2⟩,
    .sector ⟨12, [20, 19, 14, 4], 2⟩,
    .sector ⟨14, [4, 12, 9, 16], 2⟩,
    .sector ⟨14, [12, 9, 16, 4], 2⟩,
    .sector ⟨14, [9, 16, 4, 12], 1⟩,
    .sector ⟨16, [6, 14, 22], 1⟩,
    .sector ⟨16, [14, 22, 6], 1⟩,
    .sector ⟨18, [6, 22, 13, 8], 2⟩,
    .sector ⟨18, [22, 13, 8, 6], 1⟩,
    .sector ⟨18, [22, 13, 8, 6], 2⟩,
    .sector ⟨18, [13, 8, 6, 22], 1⟩,
    .sector ⟨22, [16, 21, 18], 1⟩]

def tree22616 : CoherenceTree 12 := .box (.split 2 0x84b7a386 4 6 (-145480673884387) (.close 6 0x904242909240409690646490) (.close 29 0x60b4b674b083b75353b7b5a7b3a7b397b796a37573949764b6904360b640a3b9a9b7b064b08364734360b640b3974396b084b674976480646490))

set_option maxHeartbeats 2000000 in
theorem tree22616_checked : tree22616.withAngles (PackedGram.pattern row22616Code.edges)
    (row22616Orientation : OrientationData 12).signs row22616Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22616 : FaceCase 12 Order12.bounds tab12 where
  index := 22616
  code := row22616Code
  orientation := row22616Orientation
  cuts := row22616Cuts
  tree := tree22616
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22616_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
