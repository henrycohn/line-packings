module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.box21113_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09.box21113_9_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10.box21113_10_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Box15

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21111 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21111_0) (.split (206004498580110) (box21111_1) (box21111_2))) (.split (208221114021707) (.split (207482242207841) (box21111_3) (box21111_4)) (.split (208959985835573) (box21111_5) (box21111_6)))

theorem tree21111_checked : tree21111.withAngles row21111Pattern row21111Orientation.signs row21111Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21111_0_checked (CoherenceTree.withAngles_split_of box21111_1_checked box21111_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21111_3_checked box21111_4_checked) (CoherenceTree.withAngles_split_of box21111_5_checked box21111_6_checked)))

def case21111 : FaceCase 12 Order12.bounds tab12 where
  index := 21111
  code := ⟨"12 bcd,adef,afgh,aieb,bdGj,bklc,clE,cJi,dhKL,eHk,fjI,fIg",12,0x85001810008100404000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0x659444,0xe9a5845,0x5dda54,0xd449e55,0x86de065,0x11b31275,0xb468a4,0xac2eb4,0x8566e4,0x9522f4]⟩
  orientation := row21111Orientation
  cuts := row21111Cuts
  tree := tree21111
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21111_checked

def tree21113 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21113_0) (.split (206004498580110) (box21113_1) (box21113_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21113_3) (box21113_4)) (.split (207851678114774) (box21113_5) (box21113_6))) (.split (208959985835573) (.split (208590549928640) (box21113_7) (box21113_8)) (.split (209329421742506) (box21113_9) (box21113_10))))

theorem tree21113_checked : tree21113.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21113_0_checked (CoherenceTree.withAngles_split_of box21113_1_checked box21113_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21113_3_checked box21113_4_checked) (CoherenceTree.withAngles_split_of box21113_5_checked box21113_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21113_7_checked box21113_8_checked) (CoherenceTree.withAngles_split_of box21113_9_checked box21113_10_checked))))

def case21113 : FaceCase 12 Order12.bounds tab12 where
  index := 21113
  code := ⟨"12 bcd,adef,afgh,aieb,bdGj,bklc,clE,cJi,dhL,eHk,fjl,fkIg",12,0x485001010008100404000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0x659444,0xe9a5845,0x5dda54,0xd449e55,0x86de065,0x11b31275,0x5a8a3,0x56eb3,0x10bd66e5,0x12a5a2f5]⟩
  orientation := row21113Orientation
  cuts := row21113Cuts
  tree := tree21113
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21113_checked

def row21329Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdiGH,bjc,cjkE,cEl,dKe,fLg,gLI,hJK",12,0xa10000840001400014008408401444145,[0x228404,0x1a15b38807,0x8c03,0x1c613,0x1aca14,0x15f7a44e17,0x20c23,0x152bbd026,0x1d233,0x12eb4d636,0x649444,0x725844,0x5cda54,0x6a1e54,0x22063,0x45273,0x6d6084,0x8d1894,0xa5e4c4,0x9daad4]⟩

def row21329Orientation : OrientationData 12 := .unsigned

def row21329Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 16, 13, 15], 3⟩,
    .sector ⟨8, [6, 16, 13, 15, 2], 2⟩]

def tree21329 : CoherenceTree 12 := .box (.close 3 0x316061306310)

set_option maxHeartbeats 2000000 in
theorem tree21329_checked : tree21329.withAngles (PackedGram.pattern row21329Code.edges)
    (row21329Orientation : OrientationData 12).signs row21329Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21329 : FaceCase 12 Order12.bounds tab12 where
  index := 21329
  code := row21329Code
  orientation := row21329Orientation
  cuts := row21329Cuts
  tree := tree21329
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21329_checked

def row21412Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdij,bkc,ckIJ,cJl,dlGe,eGH,fLg,hKi",12,0x85000005000a100214000400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x2a977c9027,0x1d233,0x266eb55637,0x651444,0x74d844,0x5d5a54,0x6c9e54,0x22063,0x45273,0x936084,0x8b2694,0x8de8c4,0xada0d4]⟩

def row21412Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841404504000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,13,18,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨18,17,17,12,9⟩,⟨9,8,9,3,7⟩]

def row21412Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨16, [6, 22, 13, 8], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree21412 : CoherenceTree 12 := .box (.close 18 0x635265323281325153212183215365823281325185202183325150212180213080438041)

set_option maxHeartbeats 2000000 in
theorem tree21412_checked : tree21412.withAngles (PackedGram.pattern row21412Code.edges)
    (row21412Orientation : OrientationData 12).signs row21412Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21412 : FaceCase 12 Order12.bounds tab12 where
  index := 21412
  code := row21412Code
  orientation := row21412Orientation
  cuts := row21412Cuts
  tree := tree21412
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21412_checked

def tree21513 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21513_0) (box21513_1)) (.split (204896190859312) (box21513_2) (box21513_3))) (.split (206004498580110) (.split (205635062673177) (box21513_4) (box21513_5)) (.split (206373934487043) (box21513_6) (box21513_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21513_8) (box21513_9)) (.split (207851678114774) (box21513_10) (box21513_11))) (.split (208959985835573) (.split (208590549928640) (box21513_12) (box21513_13)) (.split (209329421742506) (box21513_14) (box21513_15))))

theorem tree21513_checked : tree21513.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21513_0_checked box21513_1_checked) (CoherenceTree.withAngles_split_of box21513_2_checked box21513_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21513_4_checked box21513_5_checked) (CoherenceTree.withAngles_split_of box21513_6_checked box21513_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21513_8_checked box21513_9_checked) (CoherenceTree.withAngles_split_of box21513_10_checked box21513_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21513_12_checked box21513_13_checked) (CoherenceTree.withAngles_split_of box21513_14_checked box21513_15_checked))))

def case21513 : FaceCase 12 Order12.bounds tab12 where
  index := 21513
  code := ⟨"12 bcd,adef,afgh,aieb,bdj,bkc,ckIJ,cJl,dlG,eGH,fLg,hKi",12,0x85000005000a100204000400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x2a977c9027,0x1d233,0x266eb55637,0x651444,0x74d844,0x5d5a54,0x6c9e54,0x8936065,0x1164d275,0x8de8c4,0xada0d4]⟩
  orientation := row21513Orientation
  cuts := row21513Cuts
  tree := tree21513
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21513_checked

def row21514Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdj,bkc,ckIJ,cJl,dlKG,eGH,fLIg,hKi",12,0x85000085000a100204000400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x2a977c9027,0x1d233,0x266eb55637,0x651444,0x74d844,0x5d5a54,0x6c9e54,0x8936065,0x1164d275,0x468c3,0x560d3,0x56d03,0x5e913]⟩

def row21514Orientation : OrientationData 12 := .signed 0x122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,13,18,15,2⟩,⟨7,5,15,23,1⟩,⟨7,19,23,20,2⟩,⟨10,16,20,12,4⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨14,17,16,13,6⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,8,9,3,7⟩]

def row21514Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨20, [10, 23, 17, 12], 2⟩]

def tree21514 : CoherenceTree 12 := .split (206743370393976) (.box (.close 8 0x50323251532150212130321032852185)) (.box (.close 11 0x82535382853232102185825321533251328521852130))

set_option maxHeartbeats 2000000 in
theorem tree21514_checked : tree21514.withAngles (PackedGram.pattern row21514Code.edges)
    (row21514Orientation : OrientationData 12).signs row21514Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21514 : FaceCase 12 Order12.bounds tab12 where
  index := 21514
  code := row21514Code
  orientation := row21514Orientation
  cuts := row21514Cuts
  tree := tree21514
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21514_checked

def row21527Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdj,bkgc,cfIJh,cgl,dKG,eGL,fLI,hJK",12,0xa10000810002100204040410401444145,[0x228404,0x1a15b38807,0x8c03,0x1c613,0x1aca14,0x15f7a44e17,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x31443,0x39843,0x2da53,0x35e53,0x8936065,0x1164d275,0x6468a4,0xac1ab4,0x75a6c4,0x95ded4]⟩

def row21527Orientation : OrientationData 12 := .signed 0x4c893c0000024812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406808000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c00000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,19,18,23,2⟩,⟨7,5,23,20,1⟩,⟨7,16,20,10,2⟩,⟨10,11,12,4,10⟩,⟨1,18,14,22,0⟩,⟨1,9,22,21,0⟩,⟨1,17,21,16,0⟩,⟨19,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,8,9,3,7⟩,⟨17,12,11,13,5⟩]

def row21527Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18], 2⟩,
    .sector ⟨8, [6, 18, 2], 1⟩,
    .sector ⟨12, [4, 10, 17, 19, 14], 2⟩,
    .sector ⟨12, [4, 10, 17, 19, 14], 3⟩,
    .sector ⟨12, [10, 17, 19, 14, 4], 2⟩,
    .sector ⟨12, [17, 19, 14, 4, 10], 1⟩]

def tree21527 : CoherenceTree 12 := .box (.close 5 0x31949182935232802130)

set_option maxHeartbeats 2000000 in
theorem tree21527_checked : tree21527.withAngles (PackedGram.pattern row21527Code.edges)
    (row21527Orientation : OrientationData 12).signs row21527Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21527 : FaceCase 12 Order12.bounds tab12 where
  index := 21527
  code := row21527Code
  orientation := row21527Orientation
  cuts := row21527Cuts
  tree := tree21527
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21527_checked

def row21540Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdj,bkgc,cfkIJ,cJl,dlG,eGH,fLg,hKi",12,0x85000005000a100204000410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x2a977c9027,0x1d233,0x266eb55637,0x31443,0x74d844,0x2da53,0x6c9e54,0x8936065,0x1164d275,0x328a3,0x55ab3,0x8de8c4,0xada0d4]⟩

def row21540Orientation : OrientationData 12 := .signed 0x24aa2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044aa200000000000000000000000000000000000000000000000000000000000000000009360f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015490800000000000642520000004c893c0000024812000000000000000000000000000000000000000000000000000000000000020e20800000000000000000000006c0cf00000000000000000000000000000000000000000000000000000000000000000048680800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148120000000000000000000000000000000000000000000004184700000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,13,18,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨7,16,20,10,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,17,11,21,3⟩,⟨9,8,9,3,7⟩]

def row21540Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 1⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 3⟩,
    .sector ⟨12, [4, 10, 20, 17, 19], 3⟩,
    .sector ⟨12, [4, 10, 20, 17, 19], 4⟩,
    .sector ⟨12, [10, 20, 17, 19, 4], 2⟩,
    .sector ⟨12, [10, 20, 17, 19, 4], 3⟩,
    .sector ⟨12, [20, 17, 19, 4, 10], 1⟩,
    .sector ⟨12, [20, 17, 19, 4, 10], 2⟩,
    .sector ⟨12, [17, 19, 4, 10, 20], 1⟩,
    .sector ⟨16, [6, 22, 13], 2⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨12,4,10,20⟩]

def tree21540 : CoherenceTree 12 := .box (.split 13 0x934191a573959154a18271529386879521857382549121306310 1 7 (65918433702053) (.split 0 0x0 3 7 (71257704591910) (.close 12 0x319491a2a195914393419143934193759143739593757385) (.close 12 0x738232102187875371535371735173857185875371537385)) (.close 1 0x8751))

set_option maxHeartbeats 2000000 in
theorem tree21540_checked : tree21540.withAngles (PackedGram.pattern row21540Code.edges)
    (row21540Orientation : OrientationData 12).signs row21540Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21540 : FaceCase 12 Order12.bounds tab12 where
  index := 21540
  code := row21540Code
  orientation := row21540Orientation
  cuts := row21540Cuts
  tree := tree21540
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21540_checked

def row21605Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdjGH,bkc,cJE,cEl,dlj,eiKG,fLJ,hKi",12,0x850002010012100004008408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0xc9d1445,0x725844,0xbac9a55,0x6a1e54,0x44a064,0x8cd274,0x36483,0x4d893,0x956d04,0xbd2714]⟩

def row21605Orientation : OrientationData 12 := .unsigned

def row21605Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 13, 15], 3⟩,
    .sector ⟨8, [6, 18, 13, 15, 2], 2⟩]

def tree21605 : CoherenceTree 12 := .box (.close 3 0x316061306310)

set_option maxHeartbeats 2000000 in
theorem tree21605_checked : tree21605.withAngles (PackedGram.pattern row21605Code.edges)
    (row21605Orientation : OrientationData 12).signs row21605Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21605 : FaceCase 12 Order12.bounds tab12 where
  index := 21605
  code := row21605Code
  orientation := row21605Orientation
  cuts := row21605Cuts
  tree := tree21605
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21605_checked

def row21609Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdjGH,bkc,ckJE,cEl,dlj,eiG,fLg,hKi",12,0x850000050012100004008408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0x651444,0x725844,0x5d5a54,0x6a1e54,0x44a064,0x8cd274,0x36483,0x4d893,0x138de8c5,0x15b424d5]⟩

def row21609Orientation : OrientationData 12 := .unsigned

def row21609Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 13, 15], 3⟩,
    .sector ⟨8, [6, 18, 13, 15, 2], 2⟩]

def tree21609 : CoherenceTree 12 := .box (.close 3 0x316061306310)

set_option maxHeartbeats 2000000 in
theorem tree21609_checked : tree21609.withAngles (PackedGram.pattern row21609Code.edges)
    (row21609Orientation : OrientationData 12).signs row21609Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21609 : FaceCase 12 Order12.bounds tab12 where
  index := 21609
  code := row21609Code
  orientation := row21609Orientation
  cuts := row21609Cuts
  tree := tree21609
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21609_checked

def row21617Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdjH,bkc,cJh,cgEl,dlj,eiKG,fLJ,hKi",12,0x850002010012100004048400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0xc9d1445,0x39843,0xbac9a55,0x35e53,0x44a064,0x8cd274,0x7b6484,0x9b1c94,0x956d04,0xbd2714]⟩

def row21617Orientation : OrientationData 12 := .signed 0x17aa8868f420000000000000000000000000000000000000000000000000000000142a88000000a288b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f4200000000000000000000000000000000000000000000000000000001700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841404504000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,19,23,20,2⟩,⟨10,17,19,12,4⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨1,14,16,6,0⟩,⟨16,12,18,13,5⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,8,9,3,7⟩]

def row21617Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨8, [6, 18, 15, 2], 2⟩,
    .sector ⟨14, [4, 12, 9, 22], 2⟩,
    .sector ⟨18, [8, 16, 21, 13], 2⟩,
    .sector ⟨22, [14, 21, 16], 1⟩,
    .fan ⟨6,8,2,0⟩]

def tree21617 : CoherenceTree 12 := .split (206743370393976) (.box (.split 1 0x3270 2 3 (96914112117553) (.close 6 0x214021303210214332402130) (.close 2 0x50212130))) (.box (.split 14 0xa052a25450425041327054a742a7a754a25454a7a75454a7a274a754 0 10 (48085439368511) (.split 0 0x0 2 3 (91793136429735) (.close 13 0x3120214042102143321021433240213042103210213021433240) (.close 2 0x50212130)) (.close 1 0xa240)))

set_option maxHeartbeats 2000000 in
theorem tree21617_checked : tree21617.withAngles (PackedGram.pattern row21617Code.edges)
    (row21617Orientation : OrientationData 12).signs row21617Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21617 : FaceCase 12 Order12.bounds tab12 where
  index := 21617
  code := row21617Code
  orientation := row21617Orientation
  cuts := row21617Cuts
  tree := tree21617
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21617_checked

def row21618Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdjH,bkc,ckIJ,cEl,dlGj,eiG,fLg,hKi",12,0x850000050012100204008400401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x154bbd026,0x1d233,0x12eb55636,0x651444,0xe4cd845,0x5d5a54,0xd921e55,0x44a064,0x8cd274,0x4e2c3,0x8de8c4,0xada0d4,0x424d3]⟩

def row21618Orientation : OrientationData 12 := .signed 0x8d1920000000000000000000000000000000000000000000000000000000000000000000000016514b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066c23000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078948000000000000000017a048000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,23,1⟩,⟨7,17,23,20,2⟩,⟨10,11,12,4,9⟩,⟨1,9,14,22,0⟩,⟨1,18,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,19,18,13,5⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨17,16,17,12,19⟩,⟨9,8,9,3,7⟩]

def row21618Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 15], 2⟩,
    .sector ⟨8, [2, 6, 18, 15], 3⟩,
    .sector ⟨8, [6, 18, 15, 2], 2⟩,
    .sector ⟨8, [18, 15, 2, 6], 1⟩,
    .sector ⟨10, [2, 20, 4], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 2⟩,
    .sector ⟨12, [4, 20, 17, 19], 3⟩,
    .sector ⟨16, [6, 22, 13, 18], 2⟩,
    .sector ⟨16, [6, 22, 13, 18], 3⟩,
    .sector ⟨22, [14, 21, 16], 1⟩,
    .sector ⟨22, [14, 21, 16], 2⟩]

def tree21618 : CoherenceTree 12 := .box (.close 37 0x95435431538785a6958693867386a876857365738763756376536387538785a67386a8767683657387637563765395629281547121303210738693766573756376536387768365737653)

set_option maxHeartbeats 2000000 in
theorem tree21618_checked : tree21618.withAngles (PackedGram.pattern row21618Code.edges)
    (row21618Orientation : OrientationData 12).signs row21618Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21618 : FaceCase 12 Order12.bounds tab12 where
  index := 21618
  code := row21618Code
  orientation := row21618Orientation
  cuts := row21618Cuts
  tree := tree21618
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21618_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
