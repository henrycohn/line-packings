module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case315 : FaceCase 12 Order12.bounds tab12 where
  index := 315
  code := ⟨"11 bcd,ade,afg,aghib,bijf,cejH,ckd,dkF,dje,eiKf,gJh",11,0x2140010500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x652713bd448,0x5b8d0955a58,0x751864,0x6d5e74,0x4a083,0x2a483,0x4d693,0x46693,0x7d64a4,0x9d1cb4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨14, [6, 20, 11], 2⟩,
    .fan ⟨18,10,8,16⟩]
  tree := .box (.close 3 0x806565835083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case830 : FaceCase 12 Order12.bounds tab12 where
  index := 830
  code := ⟨"11 bcd,ade,afgh,ahib,bjkf,cekg,cfkh,cgJd,dJK,eHI,eIgf",11,0x854028100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edac0c28,0x3c68c74d238,0x31443,0x39843,0x2da53,0x35e53,0x84dc64,0x7ca274,0xa46484,0x2a883,0x55693,0x9c2a94,0x328a3,0x55ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨12, [20, 14, 4, 10], 1⟩,
    .sector ⟨14, [12, 19, 6, 4], 2⟩,
    .fan ⟨12,4,10,20⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 5 0x6021613021a76173a752)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1028 : FaceCase 12 Order12.bounds tab12 where
  index := 1028
  code := ⟨"11 bcd,adef,afgh,aieb,bdij,bkgc,cfJh,cgi,dhKe,eKG,fIJ",11,0x2810002100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x5522f6c9028,0x1d233,0x4cd8e855638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x956084,0x8d2694,0x64e8a4,0xac9ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨14, [12, 16, 4], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1030 : FaceCase 12 Order12.bounds tab12 where
  index := 1030
  code := ⟨"11 bcd,adef,afgh,aieb,bdijG,bkc,ckE,cji,dhe,ehK,fJg",11,0x2050004100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x5526f2b5028,0x1d233,0x4b08e955638,0x651444,0x5d5a54,0x22063,0x45273,0x93a084,0x6d6484,0x9d1894,0x8be694]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨8, [18, 13, 2, 6, 16], 1⟩,
    .sector ⟨14, [4, 18, 16], 1⟩,
    .sector ⟨20, [10, 19, 12], 1⟩]
  tree := .box (.close 2 0x95626531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1031 : FaceCase 12 Order12.bounds tab12 where
  index := 1031
  code := ⟨"11 bcd,adef,afgh,aieb,bdijG,bkc,ckE,cji,dhje,eihK,fJg",11,0x2050014100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x5526f2b5028,0x1d233,0x4b08e955638,0x651444,0x5d5a54,0x22063,0x45273,0x4a083,0x6d6484,0x9d1894,0x46693,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨8, [18, 13, 2, 6, 16], 1⟩,
    .sector ⟨14, [4, 18, 16], 1⟩,
    .sector ⟨20, [10, 19, 12], 1⟩]
  tree := .box (.close 2 0x95626531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1105 : FaceCase 12 Order12.bounds tab12 where
  index := 1105
  code := ⟨"11 bcd,adef,afgh,aijb,bjk,bgc,cfJKh,cgKi,dhK,dGe,eGHI",11,0xa84002140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x532678d1028,0x3cd234,0x4d606935638,0x31443,0x39843,0x2da53,0x35e53,0xa36484,0x9b2a94,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 1⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 2⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0x73a5a395a3757365)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1106 : FaceCase 12 Order12.bounds tab12 where
  index := 1106
  code := ⟨"11 bcd,adef,afgh,aijb,bjk,bgc,cfJKh,cgi,dhK,dGe,eGI",11,0x884002140404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x532678d1028,0x3cd234,0x4d606935638,0x31443,0x39843,0x2da53,0x35e53,0xa36484,0x9b2a94,0x742ac4,0xa45ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 18, 20], 2⟩,
    .sector ⟨12, [10, 19, 21, 14, 4], 2⟩,
    .sector ⟨12, [21, 14, 4, 10, 19], 1⟩,
    .sector ⟨16, [6, 14, 21], 1⟩,
    .sector ⟨16, [6, 14, 21], 2⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0x53a773a57365a351)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1134 : FaceCase 12 Order12.bounds tab12 where
  index := 1134
  code := ⟨"11 bcd,adef,afghi,ajeb,bdIk,bgc,cfkh,cgkJ,cJE,dHI,ehg",11,0x144028040021040410401444145,[0x228404,0x349f54c0808,0x8c03,0x1c613,0x1aca14,0x2c51474ce18,0x20c23,0xa651025,0x1d233,0x9ab5635,0x31443,0x39843,0x84dc44,0x2da53,0x35e53,0x7ca254,0x446464,0x9c1274,0x3a8c3,0x55ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14, 16], 2⟩,
    .sector ⟨4, [0, 10, 12, 14, 16], 3⟩,
    .sector ⟨16, [4, 19, 9], 2⟩,
    .sector ⟨20, [8, 14, 12], 1⟩,
    .sector ⟨20, [8, 14, 12], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 3 0x746074206420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1178 : FaceCase 12 Order12.bounds tab12 where
  index := 1178
  code := ⟨"11 bcd,adef,agh,ahieb,bdjf,beg,cfIk,ckd,dGj,eiK,gJh",11,0x2140010100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x751844,0x6d5e54,0x835699d1c68,0x44a064,0x8cd274,0x7d648532278,0xa4e2c4,0x84aad4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨10, [8, 12, 2], 1⟩,
    .sector ⟨16, [6, 13, 18], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 6 0x407664737653604375417531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case1180 : FaceCase 12 Order12.bounds tab12 where
  index := 1180
  code := ⟨"11 bcd,adef,agh,ahieb,bdjf,bejg,cfjI,ckd,dkG,eKgf,hJi",11,0x2500001500204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x752693c5848,0x6c0c8955e58,0x851c64,0x7d6274,0x2a483,0x4d693,0x324a3,0x4dab3,0x8d64c4,0x9d20d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 10, 18, 17], 2⟩,
    .sector ⟨12, [4, 10, 18, 17], 3⟩,
    .sector ⟨20, [14, 19, 16], 1⟩,
    .sector ⟨20, [19, 16, 14], 1⟩,
    .fan ⟨10,2,8,18⟩]
  tree := .box (.close 4 0x9872829197819841)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4781 : FaceCase 12 Order12.bounds tab12 where
  index := 4781
  code := ⟨"12 bcd,ade,afg,aghb,bhijf,cej,ckId,dle,elG,ekf,gjL,hKi",12,0x850001040000500210005001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x438c24,0x3bd234,0xca49445,0xb9d5a55,0x75ab34c5868,0x6c112a5de78,0x859c84,0x2a483,0x4d693,0x7de294,0x8de8c4,0xada0d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 14, 16, 18, 10], 1⟩,
    .sector ⟨8, [2, 14, 16, 18, 10], 2⟩,
    .sector ⟨8, [2, 14, 16, 18, 10], 3⟩,
    .sector ⟨8, [14, 16, 18, 10, 2], 2⟩,
    .sector ⟨8, [16, 18, 10, 2, 14], 1⟩,
    .sector ⟨16, [8, 22, 13], 2⟩,
    .sector ⟨18, [8, 20, 10], 1⟩,
    .sector ⟨20, [12, 18, 23], 1⟩,
    .sector ⟨22, [14, 21, 16], 1⟩]
  tree := .box (.close 3 0xa76476919681)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4955 : FaceCase 12 Order12.bounds tab12 where
  index := 4955
  code := ⟨"12 bcd,ade,afg,aghb,bif,cejkH,cIld,dlF,eGj,fik,fjL,gKh",12,0x814001010010400210021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441a55b8c28,0x3bd44645238,0x759864,0x6dde74,0x54a084,0x8cd694,0x524a3,0x7de8a4,0xad9cb4,0x4eab3,0x16ace2c5,0x10952ed5]⟩
  orientation := .signed 0x838c7000000000000000000000051069d341a7000000000000000015a20700000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae31c00000000000000000000005b8c74ab71c000000000000000000000000000000000000001c611c0000000000000000000000000000000006956700000000000000000000001a241c0000000000169847000000000000000000000000000000000148104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,10,8,10,0⟩,⟨0,7,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,8,6,14,2⟩,⟨6,14,14,11,2⟩,⟨6,4,11,5,1⟩,⟨6,5,5,13,1⟩,⟨6,17,13,16,2⟩,⟨10,12,18,10,8⟩,⟨7,11,9,17,3⟩,⟨7,16,17,12,3⟩,⟨7,13,10,15,3⟩,⟨7,9,15,7,3⟩,⟨7,3,7,3,1⟩,⟨14,15,21,11,14⟩]
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 4⟩,
    .sector ⟨12, [17, 22, 6, 4], 2⟩,
    .sector ⟨14, [6, 22, 11], 2⟩,
    .sector ⟨16, [8, 13, 18], 1⟩]
  tree := .box (.close 7 0x8164815485735173876371637652)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
