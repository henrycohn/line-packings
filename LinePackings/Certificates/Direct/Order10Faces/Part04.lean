module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Ordered-face Gram exclusions for 10 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def case12186 : FaceCase 10 Order10.bounds tab10 where
  index := 12186
  code := ⟨"10 bcd,aef,afgh,ahij,bHI,bIJgc,cfJh,cgEd,dEFj,diFG",10,0x128400a4049410401404045,[0x228404,0x338804,0x90f6c8c07,0x1e6c724617,0x1aca14,0x2bce14,0x545024,0x4c1634,0x31443,0x39843,0x2da53,0x35e53,0x825c64,0x4a063,0x7a2274,0x46673,0x4e2a3,0x326a3,0x49ab3,0x424b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 18], 2⟩,
    .sector ⟨10, [2, 17, 19, 12, 4], 1⟩,
    .sector ⟨10, [2, 17, 19, 12, 4], 2⟩,
    .sector ⟨10, [2, 17, 19, 12, 4], 3⟩,
    .sector ⟨14, [12, 9, 6, 4], 2⟩,
    .sector ⟨16, [6, 9, 11, 18], 1⟩,
    .sector ⟨16, [9, 11, 18, 6], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨18,6,16,11⟩,
    .fan ⟨18,16,11,13⟩]
  tree := .box (.close 5 0x54734391548181603160)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12259 : FaceCase 10 Order10.bounds tab10 where
  index := 12259
  code := ⟨"10 bcd,aefg,agFh,ahie,bdif,beCHj,bjIc,cFJd,dJGe,fHIg",10,0x29400214021400512444045,[0x230404,0x338804,0x120c04,0x3a4614,0x1b4a14,0x2bce14,0x29023,0x649424,0x25633,0x5cda34,0x39643,0xb4c5845,0xd821455,0x29e53,0x84dc64,0x22063,0x45273,0x7ca274,0x49ea3,0x3a6b3,0x464c3,0x4e0d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 8, 10, 12], 2⟩,
    .sector ⟨2, [8, 10, 12, 0], 2⟩,
    .sector ⟨4, [0, 12, 11, 14], 1⟩,
    .sector ⟨4, [0, 12, 11, 14], 2⟩,
    .sector ⟨4, [12, 11, 14, 0], 1⟩,
    .sector ⟨4, [12, 11, 14, 0], 2⟩,
    .sector ⟨14, [11, 19, 6, 4], 2⟩,
    .sector ⟨16, [6, 19, 13, 8], 2⟩,
    .sector ⟨18, [10, 15, 17, 12], 2⟩,
    .sector ⟨18, [10, 15, 17, 12], 3⟩,
    .sector ⟨18, [15, 17, 12, 10], 2⟩]
  tree := .box (.close 6 0x654363505376638553646350)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12260 : FaceCase 10 Order10.bounds tab10 where
  index := 12260
  code := ⟨"10 bcd,aefg,agFh,ahie,bdif,beCj,bjIc,cJd,dJGe,fHIg",10,0x29400214001400512444045,[0x230404,0x338804,0x120c04,0x3a4614,0x1b4a14,0x2bce14,0x29023,0x649424,0x25633,0x5cda34,0x74d644,0xb4c5845,0xd821455,0x549e54,0x84dc64,0x22063,0x45273,0x7ca274,0x464c3,0x4e0d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 8, 10, 12], 2⟩,
    .sector ⟨2, [8, 10, 12, 0], 2⟩,
    .sector ⟨4, [0, 12, 11, 14], 1⟩,
    .sector ⟨4, [0, 12, 11, 14], 2⟩,
    .sector ⟨4, [12, 11, 14, 0], 1⟩,
    .sector ⟨4, [12, 11, 14, 0], 2⟩,
    .sector ⟨4, [11, 14, 0, 12], 1⟩,
    .sector ⟨8, [6, 16, 10, 2], 2⟩,
    .sector ⟨16, [6, 19, 13, 8], 2⟩,
    .sector ⟨18, [10, 15, 17, 12], 2⟩,
    .sector ⟨18, [10, 15, 17, 12], 3⟩,
    .sector ⟨18, [15, 17, 12, 10], 2⟩]
  tree := .box (.close 15 0x647376536453654364716350537671956385746591655364756374636350)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12307 : FaceCase 10 Order10.bounds tab10 where
  index := 12307
  code := ⟨"10 bcd,aefg,aghi,aiFj,bjHI,bDJg,bfhc,cgJE,cEd,dFHe",10,0x8940025048410508404045,[0x230404,0x340804,0x2448c05,0x79a4615,0x1b4a14,0x2c4e14,0xa3c5025,0x31423,0x9819635,0x2da33,0x39843,0x825c44,0x35e53,0x7a2254,0x49663,0x2a673,0x3e483,0x4dc93,0x63a6a4,0x93dab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨8, [2, 18, 15, 17], 2⟩,
    .sector ⟨10, [2, 7, 19, 12], 1⟩,
    .sector ⟨10, [2, 7, 19, 12], 2⟩,
    .sector ⟨10, [7, 19, 12, 2], 2⟩,
    .sector ⟨12, [2, 10, 14, 4], 2⟩,
    .sector ⟨16, [9, 6, 4], 1⟩,
    .sector ⟨18, [6, 11, 15, 8], 2⟩,
    .sector ⟨18, [6, 11, 15, 8], 3⟩]
  tree := .split (188045128428576) (.box (.close 5 0x71637143739163713170)) (.box (.close 6 0x716464737163714373916431))
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case12410 : FaceCase 10 Order10.bounds tab10 where
  index := 12410
  code := ⟨"10 bcde,aefg,aghd,acFij,ajHfb,beDI,bIhc,cgJE,dFGj,diHe",10,0x18140284048400518405445,[0x230404,0x18803,0x448c04,0x9003,0x24613,0x1b4a14,0x14e13,0x3cd214,0x29023,0x645424,0x25633,0x5c1a34,0x39843,0x65a5c45,0xf428e55,0x35e53,0x41663,0x4a063,0x2a273,0x46673,0x3e483,0x4dc93,0x74e2c4,0x849ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 8, 2], 2⟩,
    .sector ⟨8, [0, 18, 15, 10, 2], 2⟩,
    .sector ⟨8, [18, 15, 10, 2, 0], 3⟩,
    .sector ⟨8, [15, 10, 2, 0, 18], 2⟩,
    .sector ⟨10, [2, 8, 7, 17], 2⟩,
    .sector ⟨10, [8, 7, 17, 2], 1⟩,
    .sector ⟨10, [8, 7, 17, 2], 2⟩,
    .sector ⟨14, [12, 19, 9, 4], 2⟩,
    .sector ⟨16, [6, 11, 13, 18], 2⟩,
    .sector ⟨18, [6, 16, 15, 8], 2⟩,
    .sector ⟨18, [6, 16, 15, 8], 3⟩,
    .sector ⟨18, [16, 15, 8, 6], 2⟩]
  tree := .box (.close 10 0x3176638431747163714363427391439164313170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
