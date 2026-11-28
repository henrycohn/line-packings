module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Ordered-face Gram exclusions for 10 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def case8295 : FaceCase 10 Order10.bounds tab10 where
  index := 8295
  code := ⟨"10 bcd,adef,afgh,aGHeb,bdHi,bjc,cjD,cDEI,eHj,fig",10,0x1140081000a402401444145,[0x228404,0x19b38b8807,0x8c03,0x1c613,0x1aca14,0x15f0930e17,0x20c23,0xa941025,0x1d233,0x98cd635,0x649444,0x71d844,0x5cda54,0x699e54,0x21e63,0x39273,0x41e83,0x3a293]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 13, 15, 8, 2], 1⟩]
  tree := .box (.close 1 0x6120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case8302 : FaceCase 10 Order10.bounds tab10 where
  index := 8302
  code := ⟨"10 bcd,adef,afgh,aGHeb,bdi,bjc,cjD,cDI,eHj,fig",10,0x11400810002402401444145,[0x228404,0x19b38b8807,0x8c03,0x1c613,0x1aca14,0x15f0930e17,0x20c23,0xa941025,0x1d233,0x98cd635,0x649444,0x71d844,0x5cda54,0x699e54,0x441e64,0x745274]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 13, 15, 8, 2], 1⟩]
  tree := .box (.close 1 0x6120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case8303 : FaceCase 10 Order10.bounds tab10 where
  index := 8303
  code := ⟨"10 bcd,adef,afgh,aGHeb,bdi,bjc,cjDh,cgDI,eHj,fig",10,0x11400810042402401444145,[0x228404,0x19b38b8807,0x8c03,0x1c613,0x1aca14,0x15f0930e17,0x20c23,0xa941025,0x1d233,0x98cd635,0x649444,0x39843,0x5cda54,0x35e53,0x3da63,0x441e64,0x745274,0x31c73]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 13, 15, 8, 2], 1⟩]
  tree := .box (.close 1 0x6120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case8304 : FaceCase 10 Order10.bounds tab10 where
  index := 8304
  code := ⟨"10 bcd,adef,afgh,aGHeb,bdi,bjgc,cfjD,cDI,eHj,fig",10,0x11400810002412401444145,[0x228404,0x19b38b8807,0x8c03,0x1c613,0x1aca14,0x15f0930e17,0x20c23,0xa941025,0x1d233,0x98cd635,0x31443,0x71d844,0x2da53,0x699e54,0x441e64,0x745274,0x324a3,0x4dab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 13, 15, 8, 2], 1⟩]
  tree := .box (.close 1 0x6120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case8479 : FaceCase 10 Order10.bounds tab10 where
  index := 8479
  code := ⟨"10 bcd,adef,afgh,aiGb,bGHj,bjIc,cIDE,cEJ,dJFG,eHIf",10,0x2850028400840a401404145,[0x228404,0xd09b8806,0x8c03,0x1c613,0x1aca14,0xaf944e16,0x434c24,0x549024,0x3b1234,0x4cd634,0x645444,0x725844,0x5c1a54,0x6a1e54,0x36063,0x45873,0x49e83,0x3a693,0x464a3,0x4e0b3]⟩
  orientation := .signed 0x24262000000000000000000000064f4440000066e20800000000000000000000000000000000000000000000000000000000000044a920000000000000000024812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048680800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e4b000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,18,18,10,2⟩,⟨10,15,17,12,4⟩,⟨10,11,12,4,9⟩,⟨1,17,14,19,0⟩,⟨1,19,19,16,0⟩,⟨1,14,16,6,0⟩,⟨6,13,13,8,2⟩,⟨16,5,15,18,1⟩,⟨15,8,7,12,3⟩,⟨17,9,9,19,3⟩,⟨19,12,11,16,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 13, 2], 1⟩,
    .sector ⟨6, [0, 16, 13, 2], 2⟩,
    .sector ⟨6, [16, 13, 2, 0], 2⟩,
    .sector ⟨8, [2, 13, 15, 18], 2⟩,
    .sector ⟨10, [2, 18, 17, 4], 2⟩,
    .sector ⟨10, [18, 17, 4, 2], 2⟩,
    .sector ⟨12, [4, 17, 7, 9], 1⟩,
    .sector ⟨12, [4, 17, 7, 9], 2⟩,
    .sector ⟨12, [17, 7, 9, 4], 2⟩,
    .sector ⟨14, [4, 9, 19], 1⟩,
    .sector ⟨14, [4, 9, 19], 2⟩,
    .sector ⟨16, [6, 19, 11, 13], 1⟩,
    .sector ⟨16, [6, 19, 11, 13], 2⟩,
    .sector ⟨18, [8, 15, 17, 10], 2⟩,
    .sector ⟨18, [15, 17, 10, 8], 1⟩,
    .sector ⟨18, [15, 17, 10, 8], 2⟩]
  tree := .split (188045128428576) (.box (.close 3 0x947242812130)) (.split (190588325211901) (.box (.close 28 0x7210219571947084917480438792407291529142428140818241432184602130712032108175718421848792803282414297705150212130)) (.box (.close 34 0x9152914292512170712071847084804391428791408143218460213071203210219581757184804387924362915291429132708140819342803282414321429721532130)))
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case9433 : FaceCase 10 Order10.bounds tab10 where
  index := 9433
  code := ⟨"10 bcd,adef,afgh,aijb,bjG,bJgc,cfEh,cgi,dhj,diFe",10,0x10940404040418401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2a717b5027,0x3cd234,0x258e849637,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0x6ae484,0x9a9894]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 19, 12, 4], 1⟩,
    .sector ⟨10, [2, 19, 12, 4], 2⟩]
  tree := .box (.close 1 0x9610)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10189 : FaceCase 10 Order10.bounds tab10 where
  index := 10189
  code := ⟨"10 bcd,adef,agEh,ahijb,bjCf,beHI,cIJ,cFid,dhFG,dGe",10,0x2140684021400410424145,[0x8c8a8406,0x338804,0x8c03,0x1c613,0x6b834a16,0x2bce14,0x448c24,0x29023,0x3cd234,0x25633,0x72d244,0x4cd844,0x6c9054,0x429e54,0x41c63,0x936064,0x3e273,0x8b2674,0x45ea3,0x3a0b3]⟩
  orientation := .signed 0x66c230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c88400000000000000000000000000000000000000000000000000000000000000000000000000000000002202058880100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,17,0⟩,⟨0,17,17,12,0⟩,⟨0,11,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,10,2⟩,⟨18,16,15,17,7⟩,⟨17,8,7,19,3⟩,⟨11,10,9,4,11⟩,⟨1,14,14,6,0⟩,⟨6,15,6,18,2⟩,⟨6,12,18,8,2⟩,⟨13,5,5,15,1⟩,⟨8,9,3,9,7⟩,⟨8,3,7,3,1⟩,⟨10,19,11,14,4⟩,⟨15,4,16,13,1⟩]
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 12, 9, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 5, 10], 1⟩,
    .sector ⟨8, [2, 18, 5, 10], 2⟩,
    .sector ⟨10, [2, 8, 15, 17], 2⟩,
    .sector ⟨10, [8, 15, 17, 2], 2⟩,
    .sector ⟨12, [4, 17, 19], 2⟩,
    .sector ⟨14, [4, 11, 16, 6], 2⟩]
  tree := .box (.close 5 0x90849862927182712180)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case10505 : FaceCase 10 Order10.bounds tab10 where
  index := 10505
  code := ⟨"10 bcd,adef,agFh,ahieb,bdGf,beCj,cIE,cJd,dJG,fHI",10,0x28400204001408412444145,[0x1191928407,0x338804,0x8c03,0x1c613,0xd73834a17,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x74d644,0x5a5844,0x6a1454,0x549e54,0x84dc64,0x436064,0x8b1274,0x7ca274]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [12, 11, 14, 0], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 13, 10], 2⟩,
    .sector ⟨10, [2, 8, 5, 18], 2⟩]
  tree := .box (.close 28 0x7621218771868176716276818721762171867162768176217186716276817621718661828162716282718261762121806174768182718261)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case11112 : FaceCase 10 Order10.bounds tab10 where
  index := 11112
  code := ⟨"10 bcd,adef,agh,aieb,bdHj,bjg,cfIh,cgIE,dJGH,eIf",10,0x20500a04048410400444145,[0x4628405,0x1a134b8807,0x8c03,0x1c613,0x35b4a15,0x15e8944e17,0x20c23,0x549024,0x1d233,0x4cd634,0x39843,0x35e53,0x43e064,0x8b9274,0x6464a4,0x9c1ab4,0x3a2c3,0x41ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 15, 18, 2], 2⟩,
    .sector ⟨12, [10, 17, 14, 4], 2⟩,
    .sector ⟨16, [19, 13, 15, 6], 2⟩]
  tree := .box (.close 1 0x9753)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case11580 : FaceCase 10 Order10.bounds tab10 where
  index := 11580
  code := ⟨"10 bcd,adef,aghi,aijeb,bdGH,bHIJ,cJE,cEF,cFjd,diFG",10,0x12840085028408400444145,[0x8c9a8406,0x340804,0x8c03,0x1c613,0x6b934a16,0x2c4e14,0x20c23,0x53d024,0x1d233,0x4b9634,0x725844,0x82dc44,0x6a1e54,0x7aa254,0x4a063,0x436464,0x9b1274,0x46673,0x4e2a3,0x424b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 3⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 6, 13, 15], 2⟩,
    .sector ⟨8, [2, 6, 13, 15], 3⟩,
    .sector ⟨8, [6, 13, 15, 2], 2⟩,
    .sector ⟨10, [15, 17, 19, 2], 2⟩,
    .sector ⟨16, [4, 11, 18, 6], 2⟩]
  tree := .box (.close 7 0x9073907270919281926121909740)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12155 : FaceCase 10 Order10.bounds tab10 where
  index := 12155
  code := ⟨"10 bcd,aef,afgh,ahie,bdGj,bIgc,cfEJ,cJd,dJF,eGHI",10,0x2a100084001418401444045,[0x228404,0x338804,0x120c04,0x3a4614,0x1aca14,0x2bce14,0xa8c9025,0x99c1635,0x31443,0x74d844,0x2da53,0x6c9e54,0x84dc64,0x86ae065,0x11531275,0x7ca274,0x49a83,0x32693]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [8, 10, 0], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 8], 2⟩,
    .sector ⟨6, [0, 14, 16, 8], 3⟩,
    .sector ⟨6, [14, 16, 8, 0], 2⟩,
    .sector ⟨6, [16, 8, 0, 14], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨10, [2, 17, 12, 4], 1⟩,
    .sector ⟨10, [2, 17, 12, 4], 2⟩,
    .sector ⟨12, [4, 10, 9, 19], 2⟩,
    .sector ⟨12, [10, 9, 19, 4], 1⟩,
    .sector ⟨18, [8, 13, 15, 17], 2⟩,
    .sector ⟨18, [8, 13, 15, 17], 3⟩,
    .sector ⟨18, [13, 15, 17, 8], 2⟩,
    .sector ⟨18, [15, 17, 8, 13], 1⟩]
  tree := .box (.close 10 0x8062864280424280842042866084827482548061)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12156 : FaceCase 10 Order10.bounds tab10 where
  index := 12156
  code := ⟨"10 bcd,aef,afgh,ahie,bdGj,bIgc,cfEJ,cJid,dhJF,eGHI",10,0x2a100484001418401444045,[0x228404,0x338804,0x120c04,0x3a4614,0x1aca14,0x2bce14,0xa8c9025,0x99c1635,0x31443,0x74d844,0x2da53,0x6c9e54,0x41c63,0x86ae065,0x11531275,0x3e273,0x49a83,0x32693,0x426e3,0x4a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [8, 10, 0], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 8], 2⟩,
    .sector ⟨6, [0, 14, 16, 8], 3⟩,
    .sector ⟨6, [14, 16, 8, 0], 2⟩,
    .sector ⟨6, [16, 8, 0, 14], 1⟩,
    .sector ⟨10, [2, 17, 12, 4], 1⟩,
    .sector ⟨10, [2, 17, 12, 4], 2⟩,
    .sector ⟨10, [17, 12, 4, 2], 2⟩,
    .sector ⟨12, [4, 10, 9, 19], 2⟩,
    .sector ⟨12, [10, 9, 19, 4], 1⟩,
    .sector ⟨14, [4, 19, 16, 6], 2⟩,
    .sector ⟨18, [8, 13, 15, 17], 2⟩,
    .sector ⟨18, [8, 13, 15, 17], 3⟩,
    .sector ⟨18, [13, 15, 17, 8], 2⟩]
  tree := .box (.close 11 0x86424280824042864086608482748254608280614280)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
